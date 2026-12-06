module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip D. Jevtić, Rade T. Živaljević, "Bier
   spheres of extremal volume and generalized permutohedra", arXiv:2108.00618,
   https://arxiv.org/abs/2108.00618. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00618.BierPreposets

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Geometry.Convex.Cone.Basic

/-!
# Bier Fans, Braid Refinement, and Radial Coincidence

Section 1 of `arXiv:2108.00618v1` (`bier_fans-3.tex`), formalizing
the Bier fan `Fan(K)` (Theorem 1), braid refinement (`braidFan_refines_bierFan`), ray
generators, sharp faithfulness (`bierFan_injective` / `exists_ne_bierFan_eq_two`), and radial
coincidence (Proposition 3).

## Main declarations

- `Papers.arxiv_2108_00618.bierFan`, `Papers.arxiv_2108_00618.mem_bierFan_cones`,
  `Papers.arxiv_2108_00618.isComplete_bierFan`,
  `Papers.arxiv_2108_00618.isSimplicial_bierFan`,
  `Papers.arxiv_2108_00618.braidFan_refines_bierFan`,
  `Papers.arxiv_2108_00618.bierFanFaceOrderIso`,
  `Papers.arxiv_2108_00618.bierFan_injective`,
  `Papers.arxiv_2108_00618.exists_ne_bierFan_eq_two`
- `Papers.arxiv_2108_00618.bierRayGen`, `Papers.arxiv_2108_00618.hasRayGenerators_bierFan`,
  `Papers.arxiv_2108_00618.negBierRayGen`,
  `Papers.arxiv_2108_00618.hasRayGenerators_neg_bierFan`
- `Papers.arxiv_2108_00618.radialSimplexCone`, `Papers.arxiv_2108_00618.negRadialBierCones`,
  `Papers.arxiv_2108_00618.bierFan_cones_eq_negRadialBierCones`,
  `Papers.arxiv_2108_00618.bierCone_eq_hull_oppFacetBarycenter`,
  `Papers.arxiv_2108_00618.hasRayGenerators_bierFan_oppFacetBarycenter`,
  `Papers.arxiv_2108_00618.neg_bierFan_cones_eq_posRadialBierCones`

## Source correspondence

Source file: `bier_fans-3.tex` (`arXiv:2108.00618v1`).
- Theorem 1 (`bier_fans-3.tex:181-211`): `bierFan`, `isComplete_bierFan`, `isSimplicial_bierFan`,
  `braidFan_refines_bierFan`, `bierFanFaceOrderIso`, `bierFan_injective`,
  `exists_ne_bierFan_eq_two`.
- Proposition 3 (`bier_fans-3.tex:255-280`): `radialSimplexCone`, `negRadialBierCones`,
  `bierFan_cones_eq_negRadialBierCones`, `bierCone_eq_hull_oppFacetBarycenter`,
  `hasRayGenerators_bierFan_oppFacetBarycenter`, `neg_bierFan_cones_eq_posRadialBierCones`.

## Formalization Notes

- Faithfulness in Theorem 1 (`bier_fans-3.tex:187,191`) fails for `n = 2`
  (`exists_ne_bierFan_eq_two`) and holds sharply for all `n ≠ 2` (`bierFan_injective`).
-/

public section

namespace Papers.arxiv_2108_00618

open Finset Function Set Sum
open scoped Pointwise

/-! ### 1. The Bier fan `Fan(K)` and Theorem 1 (`bier_fans-3.tex:181-211`) -/

section BierFan

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}

private lemma mem_dual_ideal_iff'' (hK : IsProperComplex K) (S : Finset (Fin n)) :
    (S : Set (Fin n)) ∈ K.alexanderDual.faceIdeal ↔
      ((Sᶜ : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := by
  obtain ⟨hn, hu⟩ := isProperComplex_iff.mp hK; have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [PreAbstractSimplicialComplex.faceIdeal_alexanderDual hu, LowerSet.mem_alexanderDual_iff,
    ← Finset.coe_compl]

private lemma singleton_mem_of_ideal' {K' : PreAbstractSimplicialComplex (Fin n)}
    {S : Finset (Fin n)} (hS : (S : Set (Fin n)) ∈ K'.faceIdeal) {i : Fin n} (hi : i ∈ S) :
    ({i} : Finset (Fin n)) ∈ K' :=
  (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp (K'.faceIdeal.lower
    (Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hi)) hS)).resolve_left
    (Finset.singleton_ne_empty i)

/-- Every vector `x : ConvexBody.zeroSumSubspace n` lies in `braidPermCone (Tuple.sort x.1)`. -/
theorem mem_braidPermCone_sort (x : ConvexBody.zeroSumSubspace n) :
    x ∈ braidPermCone (Tuple.sort x.1) :=
  mem_braidPermCone_iff.mpr (Tuple.monotone_sort x.1)

/-- **Theorem 1** (`bier_fans-3.tex:181-188`): the canonical Bier fan `Fan(K)` in
`ConvexBody.zeroSumSubspace n`, whose cones are `bierCone τ` as `τ` ranges over
`BierExtendedFace K`. -/
noncomputable def bierFan (hK : IsProperComplex K) :
    Convex.PolyhedralFan (ConvexBody.zeroSumSubspace n) where
  cones := Set.range (bierCone (K := K))
  finite_cones := Set.finite_range _
  isFG := by rintro _ ⟨τ, rfl⟩; exact fg_bierCone hK τ
  salient := by rintro _ ⟨τ, rfl⟩; exact salient_bierCone hK τ
  mem_of_isFaceOf := by
    rintro _ F ⟨τ, rfl⟩ hF
    obtain ⟨τ', _, rfl⟩ := (isFaceOf_bierCone_iff hK).mp hF; exact ⟨τ', rfl⟩
  inf_isFaceOf_left := by
    rintro _ _ ⟨τ, rfl⟩ ⟨τ', rfl⟩; rw [bierCone_inf hK]
    exact (isFaceOf_bierCone_iff hK).mpr ⟨τ ⊓ τ', inf_le_left, rfl⟩

/-- Membership in `(bierFan hK).cones`. -/
@[simp] theorem mem_bierFan_cones (hK : IsProperComplex K)
    {σ : PointedCone ℝ (ConvexBody.zeroSumSubspace n)} :
    σ ∈ (bierFan hK).cones ↔ ∃ τ : BierExtendedFace K, bierCone τ = σ := by
  rfl

/-- `bierFan hK` is complete in `ConvexBody.zeroSumSubspace n`. -/
theorem isComplete_bierFan (hK : IsProperComplex K) : (bierFan hK).IsComplete := by
  rw [Convex.PolyhedralFan.isComplete_iff]; intro x
  obtain ⟨τ, ⟨_, hle⟩, _⟩ := existsUnique_facet_braidPermCone_le_bierCone hK (Tuple.sort x.1)
  exact ⟨bierCone τ, ⟨τ, rfl⟩, hle (mem_braidPermCone_sort x)⟩

/-- `bierFan hK` is simplicial. -/
theorem isSimplicial_bierFan (hK : IsProperComplex K) : (bierFan hK).IsSimplicial := by
  rw [Convex.PolyhedralFan.isSimplicial_iff]; rintro _ ⟨τ, rfl⟩; exact isSimplicial_bierCone hK τ

/-- `braidFan n` refines `bierFan hK` (`bier_fans-3.tex:195-211`). -/
theorem braidFan_refines_bierFan (hK : IsProperComplex K) :
    (braidFan n).Refines (bierFan hK) := by
  classical
  rw [Convex.PolyhedralFan.refines_iff]; rintro _ ⟨τ, rfl⟩
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun σ hσ ↦ hσ.2)
  let block (i : Fin n) : ℕ := if i ∈ τ.fst then 0 else if i ∈ τ.snd then 2 else 1
  let R (i j : Fin n) : Prop := x.1 i < x.1 j ∨ (x.1 i = x.1 j ∧ block i ≤ block j)
  have hR : IsPreposet R := isPreposet_iff.mpr ⟨fun _ ↦ .inr ⟨rfl, le_rfl⟩, fun _ _ _ h1 h2 ↦
    match h1, h2 with
    | .inl h1, .inl h2 => .inl (h1.trans h2)
    | .inl h1, .inr ⟨e2, _⟩ => .inl (e2 ▸ h1)
    | .inr ⟨e1, _⟩, .inl h2 => .inl (e1 ▸ h2)
    | .inr ⟨e1, b1⟩, .inr ⟨e2, b2⟩ => .inr ⟨e1.trans e2, b1.trans b2⟩⟩
  have htot (i j : Fin n) : R i j ∨ R j i := by
    rcases lt_trichotomy (x.1 i) (x.1 j) with h | h | h
    · exact .inl (.inl h)
    · exact (le_total (block i) (block j)).imp (.inr ⟨h, ·⟩) (.inr ⟨h.symm, ·⟩)
    · exact .inr (.inl h)
  have hle : preposetBraidCone R ≤ bierCone τ := fun y hy ↦ by
    rw [mem_preposetBraidCone_iff] at hy; rw [mem_bierCone_iff]; intro i j hij
    have hbij : block i ≤ block j := by
      rcases (bierGenRel_iff τ).mp hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · have hj' := τ.mem_rest_iff.mp hj; simp [block, hi, hj'.1, hj'.2]
      · have hi' := τ.mem_rest_iff.mp hi; have hj' := τ.mem_rest_iff.mp hj
        simp [block, hi'.1, hi'.2, hj'.1, hj'.2]
      · have hi' := τ.mem_rest_iff.mp hi
        simp [block, hi'.1, hi'.2, Finset.disjoint_right.mp τ.disjoint hj, hj]
    exact hy i j ((lt_or_eq_of_le (mem_bierCone_iff.mp hx i j hij)).imp id fun e ↦ ⟨e, hbij⟩)
  exact Set.mem_iUnion₂.mpr
    ⟨preposetBraidCone R, ⟨mem_braidFan_cones.mpr ⟨R, hR, htot, rfl⟩, hle⟩,
      mem_preposetBraidCone_iff.mpr fun _ _ h ↦ h.elim le_of_lt (·.1.le)⟩

/-- Order isomorphism between the cone poset of `bierFan hK` and `BierExtendedFace K`. -/
noncomputable def bierFanFaceOrderIso (hK : IsProperComplex K) :
    {σ : PointedCone ℝ (ConvexBody.zeroSumSubspace n) // σ ∈ (bierFan hK).cones} ≃o
      BierExtendedFace K where
  toFun σ := σ.2.choose
  invFun τ := ⟨bierCone τ, ⟨τ, rfl⟩⟩
  left_inv σ := Subtype.ext σ.2.choose_spec
  right_inv τ := (bierCone_inj hK).mp (⟨τ, rfl⟩ : bierCone τ ∈ (bierFan hK).cones).choose_spec
  map_rel_iff' {σ₁ σ₂} := by
    change σ₁.2.choose ≤ σ₂.2.choose ↔ σ₁.1 ≤ σ₂.1
    rw [← bierCone_le_bierCone_iff hK, σ₁.2.choose_spec, σ₂.2.choose_spec]

/-- Characterization of `bierFanFaceOrderIso` via `bierCone`. -/
@[simp] theorem bierCone_bierFanFaceOrderIso (hK : IsProperComplex K)
    (σ : {σ : PointedCone ℝ (ConvexBody.zeroSumSubspace n) // σ ∈ (bierFan hK).cones}) :
    bierCone (bierFanFaceOrderIso hK σ) = σ.1 :=
  σ.2.choose_spec

/-- Inverse of `bierFanFaceOrderIso`. -/
@[simp] theorem bierFanFaceOrderIso_symm_apply (hK : IsProperComplex K)
    (τ : BierExtendedFace K) :
    ((bierFanFaceOrderIso hK).symm τ).1 = bierCone τ := by
  rfl

/-- Characterization of `bierFanFaceOrderIso` equality via `bierCone`. -/
theorem bierFanFaceOrderIso_eq_iff (hK : IsProperComplex K)
    (σ : {σ : PointedCone ℝ (ConvexBody.zeroSumSubspace n) // σ ∈ (bierFan hK).cones})
    (τ : BierExtendedFace K) :
    bierFanFaceOrderIso hK σ = τ ↔ σ.1 = bierCone τ :=
  ⟨fun h ↦ h ▸ (bierCone_bierFanFaceOrderIso hK σ).symm,
   fun h ↦ (bierCone_inj hK).mp ((bierCone_bierFanFaceOrderIso hK σ).trans h)⟩

private lemma stdCircuit_mem_bierCone_imp' (hK : IsProperComplex K) (τ : BierExtendedFace K)
    (s : Bool) {k : Fin n}
    (hk : (if s then stdCircuit k else -stdCircuit k) ∈ bierCone τ) :
    (if s then k ∈ τ.snd else k ∈ τ.fst) ∨
      ((if s then τ.snd = ∅ else τ.fst = ∅) ∧ τ.rest = {k} ∧
        (if s then τ.fst = {k}ᶜ else τ.snd = {k}ᶜ)) := by
  rw [mem_bierCone_iff] at hk
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
    by_cases hif : k ∈ τ.fst; · exact .inl hif
    have hs : ∀ a b, bierGenRel τ a b → b = k → a = k := fun a b hab hbk ↦ by
      have h := hk a b hab; subst hbk; by_contra hak; simp [stdCircuit_apply, hak] at h; linarith
    have his : k ∉ τ.snd := fun his ↦ by
      obtain ⟨b₀, hb₀⟩ := τ.rest_nonempty hK
      exact (τ.mem_rest_iff.mp hb₀).2
        (hs b₀ k ((bierGenRel_iff τ).mpr (.inr (.inr ⟨hb₀, his⟩))) rfl ▸ his)
    have hir := τ.mem_rest_iff.mpr ⟨hif, his⟩
    have hf : τ.fst = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦
      hif (hs a k ((bierGenRel_iff τ).mpr (.inl ⟨ha, hir⟩)) rfl ▸ ha)
    have hr : τ.rest = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hir, fun b hb ↦
      hs b k ((bierGenRel_iff τ).mpr (.inr (.inl ⟨hb, hir⟩))) rfl⟩
    exact .inr ⟨hf, hr, compl_compl τ.snd ▸ congrArg compl
      (by rw [← hr]; ext x; simp [hf])⟩
  · simp only [↓reduceIte] at hk ⊢
    by_cases hjs : k ∈ τ.snd; · exact .inl hjs
    have hs : ∀ a b, bierGenRel τ a b → a = k → b = k := fun a b hab hak ↦ by
      have h := hk a b hab; subst hak; by_contra hbk; simp [stdCircuit_apply, hbk] at h; linarith
    have hjf : k ∉ τ.fst := fun hjf ↦ by
      obtain ⟨b₀, hb₀⟩ := τ.rest_nonempty hK
      exact (τ.mem_rest_iff.mp hb₀).1
        (hs k b₀ ((bierGenRel_iff τ).mpr (.inl ⟨hjf, hb₀⟩)) rfl ▸ hjf)
    have hjr := τ.mem_rest_iff.mpr ⟨hjf, hjs⟩
    have hsnd : τ.snd = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦
      hjs (hs k b ((bierGenRel_iff τ).mpr (.inr (.inr ⟨hjr, hb⟩))) rfl ▸ hb)
    have hr : τ.rest = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hjr, fun b hb ↦
      hs k b ((bierGenRel_iff τ).mpr (.inr (.inl ⟨hjr, hb⟩))) rfl⟩
    exact .inr ⟨hsnd, hr, compl_compl τ.fst ▸ congrArg compl
      (by rw [← hr]; ext x; simp [hsnd])⟩

/-- Faithfulness of `bierFan` holds sharply for all `n ≠ 2`. -/
theorem bierFan_injective {K₁ K₂ : PreAbstractSimplicialComplex (Fin n)} (hn : n ≠ 2)
    (hK₁ : IsProperComplex K₁) (hK₂ : IsProperComplex K₂) (hEq : bierFan hK₁ = bierFan hK₂) :
    K₁ = K₂ := by
  classical
  obtain ⟨_, hu1⟩ := isProperComplex_iff.mp hK₁; obtain ⟨_, hu2⟩ := isProperComplex_iff.mp hK₂
  rcases Nat.lt_trichotomy n 2 with hnlt | rfl | _
  · have hn1 : n = 1 := by omega
    subst hn1; ext S
    have hno {L : PreAbstractSimplicialComplex (Fin 1)} (hu : Finset.univ ∉ L) (hS : S ∈ L) :
        False := by
      obtain ⟨⟨j, hj⟩, _⟩ := L.isRelLowerSet_faces hS
      exact hu ((Finset.eq_univ_iff_forall.mpr fun i ↦ by
        simpa only [Fin.eq_zero i, ← Fin.eq_zero j] using hj) ▸ hS)
    exact ⟨fun hS ↦ absurd hS (hno hu1), fun hS ↦ absurd hS (hno hu2)⟩
  · exact absurd rfl hn
  · have hsub {L₁ L₂ : PreAbstractSimplicialComplex (Fin n)} (hL₁ : IsProperComplex L₁)
        (hL₂ : IsProperComplex L₂) (hc : ∀ τ₁ : BierExtendedFace L₁,
          ∃ τ₂ : BierExtendedFace L₂, bierCone τ₁ = bierCone τ₂) : L₁ ≤ L₂ := fun S hS ↦ by
      let τ₁ : BierExtendedFace L₁ := ⟨S, ∅,
        PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr hS), by simp,
        Finset.disjoint_empty_right _⟩
      obtain ⟨τ₂, hcone⟩ := hc τ₁
      have hS_sub : S ⊆ τ₂.fst := fun i hi ↦ by
        have him : -stdCircuit i ∈ bierCone τ₂ := by
          rw [← hcone, bierCone_eq_hull hL₁ τ₁]; exact PointedCone.subset_hull (.inl ⟨i, hi, rfl⟩)
        rcases stdCircuit_mem_bierCone_imp' hL₂ τ₂ false him with hm | ⟨_, _, hsnd⟩
        · exact hm
        · exfalso; have hcard : 1 < ({i}ᶜ : Finset (Fin n)).card := by
            rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega
          obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp hcard
          have hr (j : Fin n) (hj : j ∈ ({i}ᶜ : Finset (Fin n))) : τ₁.rest = {j} := by
            have hjm : stdCircuit j ∈ bierCone τ₁ := by
              rw [hcone, bierCone_eq_hull hL₂ τ₂]
              exact PointedCone.subset_hull (.inr ⟨j, hsnd ▸ hj, rfl⟩)
            rcases stdCircuit_mem_bierCone_imp' hL₁ τ₁ true hjm with hjs | ⟨_, hr, _⟩
            · simp [τ₁] at hjs
            · exact hr
          exact hjne (Finset.singleton_injective ((hr j₁ hj₁).symm.trans (hr j₂ hj₂)))
      exact (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp
        (L₂.faceIdeal.lower (Finset.coe_subset.mpr hS_sub) τ₂.fst_mem)).resolve_left
        (L₁.isRelLowerSet_faces hS).1.ne_empty
    exact le_antisymm
      (hsub hK₁ hK₂ fun τ₁ ↦ let ⟨τ₂, h⟩ := (by rw [← hEq]; exact ⟨τ₁, rfl⟩ :
        bierCone τ₁ ∈ (bierFan hK₂).cones); ⟨τ₂, h.symm⟩)
      (hsub hK₂ hK₁ fun τ₂ ↦ let ⟨τ₁, h⟩ := (by rw [hEq]; exact ⟨τ₂, rfl⟩ :
        bierCone τ₂ ∈ (bierFan hK₁).cones); ⟨τ₁, h.symm⟩)

/-- Counterexample showing faithfulness of `bierFan` fails at `n = 2` (`bier_fans-3.tex:187`). -/
theorem exists_ne_bierFan_eq_two :
    ∃ (K₁ K₂ : PreAbstractSimplicialComplex (Fin 2))
      (hK₁ : IsProperComplex K₁) (hK₂ : IsProperComplex K₂),
      K₁ ≠ K₂ ∧ bierFan hK₁ = bierFan hK₂ := by
  classical
  let K₁ : PreAbstractSimplicialComplex (Fin 2) := { faces := ∅, isRelLowerSet_faces := by simp }
  let K₂ : PreAbstractSimplicialComplex (Fin 2) :=
    { faces := {({0} : Finset (Fin 2))}
      isRelLowerSet_faces := fun {_} h ↦ ⟨by subst h; simp, fun {_} hsub hne ↦ by
        subst h; rwa [Finset.subset_singleton_iff, or_iff_right hne.ne_empty] at hsub⟩ }
  have hK₁ : IsProperComplex K₁ := isProperComplex_iff.mpr ⟨by decide, fun h ↦ by cases h⟩
  have hK₂ : IsProperComplex K₂ := isProperComplex_iff.mpr ⟨by decide, fun h ↦
    absurd (congrArg Finset.card (Set.mem_singleton_iff.mp h)) (by decide)⟩
  have hne : K₁ ≠ K₂ := fun h ↦ by
    have hm : ({0} : Finset (Fin 2)) ∈ K₂ := rfl; rw [← h] at hm; cases hm
  have h01 : stdCircuit (n := 2) 1 = -stdCircuit (n := 2) 0 := by
    apply Subtype.ext; ext j; fin_cases j <;> simp [stdCircuit_apply] <;> norm_num
  have hd1 (S : Finset (Fin 2)) (hS : S ≠ Finset.univ) :
      ((S : Finset (Fin 2)) : Set (Fin 2)) ∈ K₁.alexanderDual.faceIdeal := by
    rw [mem_dual_ideal_iff'' hK₁]; intro hm
    rcases PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hm with he | he
    · exact hS (compl_compl S ▸ he ▸ Finset.compl_empty)
    · cases he
  have h0d2 : (({0} : Finset (Fin 2)) : Set (Fin 2)) ∈ K₂.alexanderDual.faceIdeal := by
    rw [mem_dual_ideal_iff'' hK₂]; intro hm
    rcases PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hm with he | he
    · exact absurd (congrArg (1 ∈ ·) he) (by decide)
    · exact absurd (congrArg (0 ∈ ·) (Set.mem_singleton_iff.mp he)) (by decide)
  let target : Set (PointedCone ℝ (ConvexBody.zeroSumSubspace 2)) :=
    {⊥, PointedCone.hull ℝ {stdCircuit 0}, PointedCone.hull ℝ {-stdCircuit 0}}
  have h1_eq : (bierFan hK₁).cones = target := Set.Subset.antisymm (by
    rintro _ ⟨τ, rfl⟩
    have hfst : τ.fst = ∅ := (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp
      τ.fst_mem).elim id fun h ↦ by cases h
    rw [bierCone_eq_hull hK₁ τ, hfst]
    by_cases h0 : (0 : Fin 2) ∈ τ.snd <;> by_cases h1 : (1 : Fin 2) ∈ τ.snd
    · exfalso; obtain ⟨b, hb⟩ := τ.rest_nonempty hK₁
      exact (τ.mem_rest_iff.mp hb).2 (by fin_cases b <;> assumption)
    · have : τ.snd = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨h0, fun k hk ↦ by fin_cases k <;> [rfl; exact absurd hk h1]⟩
      simp [this, target]
    · have : τ.snd = {1} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨h1, fun k hk ↦ by fin_cases k <;> [exact absurd hk h0; rfl]⟩
      simp [this, h01, target]
    · have : τ.snd = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k ↦ by
        fin_cases k <;> assumption
      simp [this, Submodule.span_empty, target]) (by
    rintro C (rfl | rfl | rfl)
    · exact ⟨⊥, by rw [bierCone_eq_hull hK₁ ⊥]; simp [Submodule.span_empty]⟩
    · exact ⟨⟨∅, {0}, by simp, hd1 {0} (by decide), Finset.disjoint_empty_left _⟩,
        by rw [bierCone_eq_hull hK₁ _]; simp⟩
    · exact ⟨⟨∅, {1}, by simp, hd1 {1} (by decide), Finset.disjoint_empty_left _⟩,
        by rw [bierCone_eq_hull hK₁ _]; simp [h01]⟩)
  have h2_eq : (bierFan hK₂).cones = target := Set.Subset.antisymm (by
    rintro _ ⟨τ, rfl⟩
    have hfst : τ.fst = ∅ ∨ τ.fst = {0} :=
      PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp τ.fst_mem
    have h1ns : (1 : Fin 2) ∉ τ.snd := fun h1s ↦ by
      have hs : ((τ.sndᶜ : Finset (Fin 2)) : Set (Fin 2)) ⊆
          (({0} : Finset (Fin 2)) : Set (Fin 2)) := fun i hi ↦ by
        fin_cases i
        · simp
        · exact absurd h1s (by simpa [Finset.mem_coe, Finset.mem_compl] using hi)
      exact ((mem_dual_ideal_iff'' hK₂ τ.snd).mp τ.snd_mem) (K₂.faceIdeal.lower hs
        (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr
          (.inr (rfl : ({0} : Finset (Fin 2)) ∈ K₂))))
    have hsnd : τ.snd = ∅ ∨ τ.snd = {0} := by
      by_cases h0s : (0 : Fin 2) ∈ τ.snd
      · exact .inr (Finset.eq_singleton_iff_unique_mem.mpr
          ⟨h0s, fun k hk ↦ by fin_cases k <;> [rfl; exact absurd hk h1ns]⟩)
      · exact .inl (Finset.eq_empty_iff_forall_notMem.mpr fun k ↦ by fin_cases k <;> assumption)
    rw [bierCone_eq_hull hK₂ τ]; rcases hfst with hf | hf <;> rcases hsnd with hs | hs
    · simp [hf, hs, Submodule.span_empty, target]
    · simp [hf, hs, target]
    · simp [hf, hs, target]
    · exact absurd (hf ▸ Finset.mem_singleton_self 0)
        (Finset.disjoint_right.mp τ.disjoint (hs ▸ Finset.mem_singleton_self 0))) (by
    rintro C (rfl | rfl | rfl)
    · exact ⟨⊥, by rw [bierCone_eq_hull hK₂ ⊥]; simp [Submodule.span_empty]⟩
    · exact ⟨⟨∅, {0}, by simp, h0d2, Finset.disjoint_empty_left _⟩,
        by rw [bierCone_eq_hull hK₂ _]; simp⟩
    · exact ⟨⟨{0}, ∅, PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr rfl),
        by simp, Finset.disjoint_empty_right _⟩, by rw [bierCone_eq_hull hK₂ _]; simp⟩)
  exact ⟨K₁, K₂, hK₁, hK₂, hne, Convex.PolyhedralFan.ext (h1_eq.trans h2_eq.symm)⟩

/-- Canonical ray generator map on `bierVertices K`: `-stdCircuit` on left, `stdCircuit` on right.
-/
noncomputable def bierRayGen {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (v : bierVertices K) : ConvexBody.zeroSumSubspace n :=
  Sum.elim (fun i ↦ -stdCircuit i) stdCircuit v.1

/-- Evaluation of `bierRayGen`. -/
theorem bierRayGen_apply {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (v : bierVertices K) :
    bierRayGen v = Sum.elim (fun i ↦ -stdCircuit i) stdCircuit v.1 := by rfl

/-- Negated ray generator map: `stdCircuit` on left, `-stdCircuit` on right. -/
noncomputable def negBierRayGen {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (v : bierVertices K) : ConvexBody.zeroSumSubspace n :=
  Sum.elim stdCircuit (fun j ↦ -stdCircuit j) v.1

/-- Evaluation of `negBierRayGen`. -/
theorem negBierRayGen_apply {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (v : bierVertices K) :
    negBierRayGen v = Sum.elim stdCircuit (fun j ↦ -stdCircuit j) v.1 := by rfl

private lemma mem_bierVertices_inl {i : Fin n} (h : ({i} : Finset (Fin n)) ∈ K) :
    Sum.inl i ∈ bierVertices K :=
  mem_bierVertices_iff.mpr (mem_bierSphere_iff.mpr ⟨⟨.inl i, Finset.mem_singleton_self _⟩,
    .inr ((Finset.ext fun _ ↦ by simp [Finset.mem_toLeft] :
      ({Sum.inl i} : Finset (Fin n ⊕ Fin n)).toLeft = {i}) ▸ h),
    .inl (Finset.ext fun _ ↦ by simp [Finset.mem_toRight]),
    by rw [show ({Sum.inl i} : Finset (Fin n ⊕ Fin n)).toRight = ∅ from
      Finset.ext fun _ ↦ by simp [Finset.mem_toRight]]; exact Finset.disjoint_empty_right _⟩)

private lemma mem_bierVertices_inr {j : Fin n} (h : ({j} : Finset (Fin n)) ∈ K.alexanderDual) :
    Sum.inr j ∈ bierVertices K :=
  mem_bierVertices_iff.mpr (mem_bierSphere_iff.mpr ⟨⟨.inr j, Finset.mem_singleton_self _⟩,
    .inl (Finset.ext fun _ ↦ by simp [Finset.mem_toLeft]),
    .inr ((Finset.ext fun _ ↦ by simp [Finset.mem_toRight] :
      ({Sum.inr j} : Finset (Fin n ⊕ Fin n)).toRight = {j}) ▸ h),
    by rw [show ({Sum.inr j} : Finset (Fin n ⊕ Fin n)).toLeft = ∅ from
      Finset.ext fun _ ↦ by simp [Finset.mem_toLeft]]; exact Finset.disjoint_empty_left _⟩)

private lemma hasRayGenerators_mapEquiv {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {Δ : Convex.PolyhedralFan E} {v : ι → E}
    (hv : Δ.HasRayGenerators v) (e : E ≃ₗ[ℝ] F) :
    (Δ.mapEquiv e).HasRayGenerators (e ∘ v) := by
  rw [Convex.PolyhedralFan.hasRayGenerators_iff]
  have hmap (s : Set E) : PointedCone.map (e : E →ₗ[ℝ] F) (PointedCone.hull ℝ s) =
      PointedCone.hull ℝ (e '' s) := by simp [PointedCone.map, Submodule.map_span]
  refine ⟨fun i ↦ e.map_ne_zero_iff.mpr (hv.ne_zero i), fun i j hij ↦ hv.injective_hull ?_,
    ?_, fun i ↦ ?_⟩
  · have h' : PointedCone.hull ℝ (e '' {v i}) = PointedCone.hull ℝ (e '' {v j}) := by
      simpa using hij
    rw [← hmap, ← hmap] at h'
    simpa [PointedCone.map_map, e.symm_comp, PointedCone.map_id] using
      congrArg (PointedCone.map (e.symm : F →ₗ[ℝ] E)) h'
  · rintro _ ⟨σ, hσ, rfl⟩
    have himg : (e ∘ v) '' {i | (e ∘ v) i ∈ PointedCone.map (e : E →ₗ[ℝ] F) σ} =
        e '' (v '' {i | v i ∈ σ}) := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, PointedCone.mem_map]
      exact ⟨by rintro ⟨i, ⟨x, hx, hxe⟩, rfl⟩; exact ⟨v i, ⟨i, (e.injective hxe) ▸ hx, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, ⟨v i, hi, rfl⟩, rfl⟩⟩
    rw [himg, ← hmap, ← hv.cone_eq_hull hσ]
  · rw [Convex.PolyhedralFan.mem_mapEquiv_cones]
    refine ⟨PointedCone.hull ℝ {v i}, hv.ray_mem_cones i, ?_⟩; rw [hmap, Set.image_singleton]; rfl

private lemma two_le_of_bierVertex (hK : IsProperComplex K) (v : bierVertices K) : 2 ≤ n := by
  obtain ⟨hn, huniv⟩ := isProperComplex_iff.mp hK; by_contra hlt; have hn1 : n = 1 := by omega
  subst hn1; have hm := mem_bierSphere_iff.mp (mem_bierVertices_iff.mp v.2)
  rcases h : v.1 with i | j
  · have hl : ({Sum.inl i} : Finset (Fin 1 ⊕ Fin 1)).toLeft = Finset.univ := by
      ext k; simp [Fin.eq_zero k, Fin.eq_zero i]
    exact huniv ((hl ▸ h ▸ hm.2.1).resolve_left Finset.univ_nonempty.ne_empty)
  · have hr : ({Sum.inr j} : Finset (Fin 1 ⊕ Fin 1)).toRight = {j} :=
      Finset.ext fun _ ↦ by simp [Finset.mem_toRight]
    have hK_r := hm.2.2.1; rw [h, hr] at hK_r
    have hid := (mem_dual_ideal_iff'' hK {j}).mp
      (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr
        (.inr (hK_r.resolve_left (Finset.singleton_ne_empty j))))
    have he : (({j} : Finset (Fin 1))ᶜ : Finset (Fin 1)) = ∅ := by
      ext k; simp [Fin.eq_zero k, Fin.eq_zero j]
    rw [he] at hid; exact hid (by simp)

/-- `bierFan hK` has ray generators `bierRayGen`. -/
theorem hasRayGenerators_bierFan (hK : IsProperComplex K) :
    (bierFan hK).HasRayGenerators (bierRayGen (K := K)) := by
  classical
  rw [Convex.PolyhedralFan.hasRayGenerators_iff]
  have hne0 (v : bierVertices K) : bierRayGen v ≠ 0 := by
    have hn2 := two_le_of_bierVertex hK v; rw [bierRayGen_apply]
    rcases v.1 with i | j
    exacts [neg_ne_zero.mpr (stdCircuit_ne_zero hn2 i), stdCircuit_ne_zero hn2 j]
  have hray {x y : ConvexBody.zeroSumSubspace n} (hx : x ≠ 0)
      (h : PointedCone.hull ℝ ({x} : Set _) = PointedCone.hull ℝ ({y} : Set _)) :
      ∃ c : ℝ, 0 < c ∧ c • y = x := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (h ▸ PointedCone.subset_hull (Set.mem_singleton x))
    exact ⟨c.1, lt_of_le_of_ne c.2 fun h0 ↦
      hx (by rw [← hc]; change c.1 • y = 0; rw [← h0, zero_smul]), hc⟩
  have hsame {i j : Fin n} {c : ℝ} (hn2 : 2 ≤ n) (hc : 0 < c)
      (h : c • stdCircuit j = stdCircuit i) : i = j := by
    by_contra hij; have he := congrArg (fun x : ConvexBody.zeroSumSubspace n ↦ x.1 j) h
    simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, stdCircuit_apply,
      Ne.symm hij, ite_true, ite_false] at he
    have : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hn2)
    have : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega)); nlinarith
  have hopp {i j : Fin n} {c : ℝ} (hn2 : 2 ≤ n) (hc : 0 < c)
      (hi : ({Sum.inl i} : Finset (Fin n ⊕ Fin n)) ∈ bierSphere K)
      (hj : ({Sum.inr j} : Finset (Fin n ⊕ Fin n)) ∈ bierSphere K)
      (h : c • stdCircuit j = -stdCircuit i) : False := by
    have h0 : stdCircuit i + c • stdCircuit j = 0 := by rw [h, add_neg_cancel]
    by_cases hij : i = j
    · subst hij; rcases smul_eq_zero.mp (by rw [add_smul, one_smul]; exact h0 :
          (1 + c) • stdCircuit i = 0) with h1 | h2
      · linarith
      · exact stdCircuit_ne_zero hn2 i h2
    · rcases lt_or_eq_of_le hn2 with hn3 | hn2e
      · obtain ⟨k, hk⟩ := Finset.card_pos.mp (by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two; omega :
          0 < (Finset.univ \ ({i, j} : Finset (Fin n))).card)
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have he := congrArg (fun x : ConvexBody.zeroSumSubspace n ↦ x.1 k) h0
        simp only [Submodule.coe_add, PiLp.add_apply, SetLike.val_smul, PiLp.smul_apply,
          smul_eq_mul, stdCircuit_apply, hk.2.1, hk.2.2, ite_false, ZeroMemClass.coe_zero,
          PiLp.zero_apply] at he
        have : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega)); nlinarith
      · subst hn2e
        have hiK : ({i} : Finset (Fin 2)) ∈ K := ((Finset.ext fun _ ↦ by
          simp [Finset.mem_toLeft] : ({Sum.inl i} : Finset (Fin 2 ⊕ Fin 2)).toLeft = {i}) ▸
          (mem_bierSphere_iff.mp hi).2.1).resolve_left (Finset.singleton_ne_empty i)
        have hjK : ({j} : Finset (Fin 2)) ∈ K.alexanderDual := ((Finset.ext fun _ ↦ by
          simp [Finset.mem_toRight] : ({Sum.inr j} : Finset (Fin 2 ⊕ Fin 2)).toRight = {j}) ▸
          (mem_bierSphere_iff.mp hj).2.2.1).resolve_left (Finset.singleton_ne_empty j)
        have hcomp : (({j} : Finset (Fin 2))ᶜ : Finset (Fin 2)) = {i} := by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
        have hid := (mem_dual_ideal_iff'' hK {j}).mp
          (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr hjK))
        rw [hcomp] at hid
        exact hid (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr hiK))
  refine ⟨hne0, fun v₁ v₂ hcone ↦ ?_, fun σ hσ ↦ ?_, fun v ↦ ?_⟩
  · have hn2 := two_le_of_bierVertex hK v₁; apply Subtype.ext
    rcases hv1 : v₁.1 with i₁ | j₁ <;> rcases hv2 : v₂.1 with i₂ | j₂
    · obtain ⟨c, hc, he⟩ := hray (hne0 v₁) hcone
      simp only [bierRayGen, hv1, hv2, Sum.elim_inl, smul_neg, neg_inj] at he
      exact congrArg Sum.inl (hsame hn2 hc he)
    · obtain ⟨c, hc, he⟩ := hray (hne0 v₁) hcone
      simp only [bierRayGen, hv1, hv2, Sum.elim_inl, Sum.elim_inr] at he
      exact False.elim (hopp hn2 hc (hv1 ▸ mem_bierVertices_iff.mp v₁.2)
        (hv2 ▸ mem_bierVertices_iff.mp v₂.2) he)
    · obtain ⟨d, hd, he⟩ := hray (hne0 v₂) hcone.symm
      simp only [bierRayGen, hv1, hv2, Sum.elim_inl, Sum.elim_inr] at he
      exact False.elim (hopp hn2 hd (hv2 ▸ mem_bierVertices_iff.mp v₂.2)
        (hv1 ▸ mem_bierVertices_iff.mp v₁.2) he)
    · obtain ⟨c, hc, he⟩ := hray (hne0 v₁) hcone
      simp only [bierRayGen, hv1, hv2, Sum.elim_inr] at he
      exact congrArg Sum.inr (hsame hn2 hc he)
  · obtain ⟨τ, rfl⟩ := hσ
    refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ hv)
    rw [bierCone_eq_hull hK τ]; refine Submodule.span_le.mpr ?_
    rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact PointedCone.subset_hull ⟨⟨.inl i, mem_bierVertices_inl
        (singleton_mem_of_ideal' τ.fst_mem hi)⟩, PointedCone.subset_hull (.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact PointedCone.subset_hull ⟨⟨.inr j, mem_bierVertices_inr
        (singleton_mem_of_ideal' τ.snd_mem hj)⟩, PointedCone.subset_hull (.inr ⟨j, hj, rfl⟩), rfl⟩
  · have hm := mem_bierSphere_iff.mp (mem_bierVertices_iff.mp v.2); rcases hv : v.1 with i | j
    · rw [hv] at hm
      let τ : BierExtendedFace K := ⟨{i}, ∅,
        PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr ((Finset.ext fun _ ↦ by
          simp [Finset.mem_toLeft] :
          ({Sum.inl i} : Finset (Fin n ⊕ Fin n)).toLeft = {i}) ▸ hm.2.1),
        by simp, Finset.disjoint_empty_right _⟩
      refine ⟨τ, ?_⟩; rw [bierCone_eq_hull hK τ, bierRayGen_apply, hv]; simp [τ]
    · rw [hv] at hm
      let τ : BierExtendedFace K := ⟨∅, {j}, by simp,
        PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr ((Finset.ext fun _ ↦ by
          simp [Finset.mem_toRight] : ({Sum.inr j} : Finset (Fin n ⊕ Fin n)).toRight = {j}) ▸
          hm.2.2.1), Finset.disjoint_empty_left _⟩
      refine ⟨τ, ?_⟩; rw [bierCone_eq_hull hK τ, bierRayGen_apply, hv]; simp [τ]

/-- The negated Bier fan `(bierFan hK).mapEquiv (LinearEquiv.neg ℝ)` has ray generators
`negBierRayGen`. -/
theorem hasRayGenerators_neg_bierFan (hK : IsProperComplex K) :
    ((bierFan hK).mapEquiv (LinearEquiv.neg ℝ :
        ConvexBody.zeroSumSubspace n ≃ₗ[ℝ] ConvexBody.zeroSumSubspace n)).HasRayGenerators
      (negBierRayGen (K := K)) := by
  have hcomp : ((LinearEquiv.neg ℝ :
        ConvexBody.zeroSumSubspace n ≃ₗ[ℝ] ConvexBody.zeroSumSubspace n) ∘
      bierRayGen (K := K)) = negBierRayGen (K := K) := by
    funext v; rcases hv : v.1 with i | j <;> simp [bierRayGen, negBierRayGen, hv]
  rw [← hcomp]
  exact hasRayGenerators_mapEquiv (hasRayGenerators_bierFan hK)
    (LinearEquiv.neg ℝ : ConvexBody.zeroSumSubspace n ≃ₗ[ℝ] ConvexBody.zeroSumSubspace n)

end BierFan

/-! ### 2. Coincidence with the radial fan (Proposition 3, `bier_fans-3.tex:255-280`) -/

section PropCoincidence

/-- The radial cone `Cone(R_b(S) * R_{-b}(T))` spanned by `bierSimplex b S T`. -/
def radialSimplexCone {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) (S T : Finset (Fin n)) : PointedCone ℝ E :=
  PointedCone.hull ℝ (bierSimplex b S T)

/-- Definitional unfolding of `radialSimplexCone`. -/
theorem radialSimplexCone_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) (S T : Finset (Fin n)) :
    radialSimplexCone b S T = PointedCone.hull ℝ (bierSimplex b S T) := by rfl

/-- The cone collection `Cone_{∓δ}(K)` generated by `bierSimplex (-stdCircuit)` over
`bierSphere K` (including `⊥`). -/
noncomputable def negRadialBierCones {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    Set (PointedCone ℝ (ConvexBody.zeroSumSubspace n)) :=
  {C | ∃ σ ∈ bierSphere K, C = radialSimplexCone (-stdCircuit) σ.toLeft σ.toRight} ∪ {⊥}

/-- Definitional unfolding of `negRadialBierCones`. -/
theorem negRadialBierCones_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    negRadialBierCones K =
      {C | ∃ σ ∈ bierSphere K, C = radialSimplexCone (-stdCircuit) σ.toLeft σ.toRight} ∪
        {⊥} := by rfl

private lemma hull_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) :
    PointedCone.hull ℝ (convexHull ℝ s) = PointedCone.hull ℝ s :=
  le_antisymm
    (Submodule.span_le.mpr (convexHull_min PointedCone.subset_hull (PointedCone.hull ℝ s).convex))
    (Submodule.span_mono (subset_convexHull ℝ s))

private lemma radialSimplexCone_neg_eq {n : ℕ} (S T : Finset (Fin n)) :
    radialSimplexCone (-stdCircuit) S T =
      PointedCone.hull ℝ (((fun i ↦ -stdCircuit i) '' (S : Set (Fin n))) ∪
        ((fun j ↦ stdCircuit j) '' (T : Set (Fin n)))) := by
  rw [radialSimplexCone_def, bierSimplex_def, hull_convexHull]
  have hneg : (-(-stdCircuit : Fin n → ConvexBody.zeroSumSubspace n)) = stdCircuit := neg_neg _
  rw [hneg]; rfl

/-- **Proposition 3** (`bier_fans-3.tex:255-263`): `(bierFan hK).cones = negRadialBierCones K`. -/
theorem bierFan_cones_eq_negRadialBierCones {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) : (bierFan hK).cones = negRadialBierCones K := by
  ext C; rw [mem_bierFan_cones, negRadialBierCones_def]; constructor
  · rintro ⟨τ, rfl⟩; by_cases hbot : τ = ⊥
    · right; subst hbot; rw [bierCone_eq_hull hK ⊥]; simp [Submodule.span_empty]
    · left; refine ⟨τ.toFinset, τ.toFinset_mem_bierSphere_iff.mpr hbot, ?_⟩
      rw [τ.toLeft_toFinset, τ.toRight_toFinset, radialSimplexCone_neg_eq, bierCone_eq_hull hK τ]
  · rintro (⟨σ, hσ, rfl⟩ | rfl)
    · let τ := (bierSphereOrderIsoExtendedFace K ⟨σ, hσ⟩).1
      exact ⟨τ, by rw [bierCone_eq_hull hK τ, radialSimplexCone_neg_eq,
        bierSphereOrderIsoExtendedFace_apply_fst, bierSphereOrderIsoExtendedFace_apply_snd]⟩
    · exact ⟨⊥, by rw [bierCone_eq_hull hK ⊥]; simp [Submodule.span_empty]⟩

private lemma oppFacetBarycenter_eq_smul_neg {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    oppFacetBarycenter i = ((n : ℝ) - 1)⁻¹ • (-stdCircuit i) := by
  rw [oppFacetBarycenter_eq_neg_smul hn i, neg_smul, ← smul_neg]

private lemma neg_stdCircuit_eq_smul_opp {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    -stdCircuit i = ((n : ℝ) - 1) • oppFacetBarycenter i := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [oppFacetBarycenter_eq_smul_neg hn i, ← mul_smul, mul_inv_cancel₀ (by linarith), one_smul]

private lemma hull_singleton_oppFacetBarycenter {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    PointedCone.hull ℝ ({oppFacetBarycenter i} : Set (ConvexBody.zeroSumSubspace n)) =
      PointedCone.hull ℝ ({-stdCircuit i} : Set (ConvexBody.zeroSumSubspace n)) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · change oppFacetBarycenter i ∈ PointedCone.hull ℝ ({-stdCircuit i} : Set _)
    rw [oppFacetBarycenter_eq_smul_neg hn i]
    exact PointedCone.smul_mem _ (inv_pos.mpr hp).le (PointedCone.subset_hull rfl)
  · change -stdCircuit i ∈ PointedCone.hull ℝ ({oppFacetBarycenter i} : Set _)
    rw [neg_stdCircuit_eq_smul_opp hn i]
    exact PointedCone.smul_mem _ hp.le (PointedCone.subset_hull rfl)

/-- Opposite-barycenter ray representation of `bierCone τ` for `2 ≤ n` (`bier_fans-3.tex:267`).
-/
theorem bierCone_eq_hull_oppFacetBarycenter {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hn : 2 ≤ n) (hK : IsProperComplex K) (τ : BierExtendedFace K) :
    bierCone τ = PointedCone.hull ℝ
      ((oppFacetBarycenter '' (τ.fst : Set (Fin n))) ∪
        (stdCircuit '' (τ.snd : Set (Fin n)))) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [bierCone_eq_hull hK τ]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · rw [SetLike.mem_coe]; dsimp only; rw [neg_stdCircuit_eq_smul_opp hn i]
      exact PointedCone.smul_mem _ hp.le (PointedCone.subset_hull (.inl ⟨i, hi, rfl⟩))
    · exact PointedCone.subset_hull (.inr ⟨j, hj, rfl⟩)
  · rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · rw [SetLike.mem_coe, oppFacetBarycenter_eq_smul_neg hn i]
      exact PointedCone.smul_mem _ (inv_pos.mpr hp).le
        (PointedCone.subset_hull (.inl ⟨i, hi, rfl⟩))
    · exact PointedCone.subset_hull (.inr ⟨j, hj, rfl⟩)

/-- Opposite-barycenter ray generators for `bierFan hK` when `2 ≤ n` (`bier_fans-3.tex:267`). -/
theorem hasRayGenerators_bierFan_oppFacetBarycenter {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hn : 2 ≤ n) (hK : IsProperComplex K) :
    (bierFan hK).HasRayGenerators
      (fun v : bierVertices K ↦ Sum.elim oppFacetBarycenter stdCircuit v.1) := by
  have hv := hasRayGenerators_bierFan hK; rw [Convex.PolyhedralFan.hasRayGenerators_iff] at hv ⊢
  have hs (v : bierVertices K) :
      PointedCone.hull ℝ ({Sum.elim oppFacetBarycenter stdCircuit v.1} : Set _) =
        PointedCone.hull ℝ ({bierRayGen v} : Set _) := by
    rcases h : v.1 with i | j
    · simpa [bierRayGen, h] using hull_singleton_oppFacetBarycenter hn i
    · simp [bierRayGen, h]
  refine ⟨fun v ↦ ?_, fun v₁ v₂ h ↦ hv.2.1 (by simpa only [hs] using h), ?_, fun v ↦ ?_⟩
  · rcases v.1 with i | j
    · rw [Sum.elim_inl, oppFacetBarycenter_eq_neg_smul hn i, neg_smul, neg_ne_zero]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact smul_ne_zero (inv_ne_zero (by linarith)) (stdCircuit_ne_zero hn i)
    · exact stdCircuit_ne_zero hn j
  · rintro _ ⟨τ, rfl⟩
    refine le_antisymm (le_trans (bierCone_eq_hull_oppFacetBarycenter hn hK τ).le
      (Submodule.span_le.mpr ?_)) (Submodule.span_le.mpr fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ hv)
    rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact PointedCone.subset_hull ⟨⟨.inl i, mem_bierVertices_inl
        (singleton_mem_of_ideal' τ.fst_mem hi)⟩,
        by rw [bierCone_eq_hull_oppFacetBarycenter hn hK τ]
           exact PointedCone.subset_hull (.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact PointedCone.subset_hull ⟨⟨.inr j, mem_bierVertices_inr
        (singleton_mem_of_ideal' τ.snd_mem hj)⟩,
        by rw [bierCone_eq_hull_oppFacetBarycenter hn hK τ]
           exact PointedCone.subset_hull (.inr ⟨j, hj, rfl⟩), rfl⟩
  · rw [hs v]; exact hv.2.2.2 v

/-- The negated Bier fan coincides with the positive radial fan generated by
`bierSimplex stdCircuit`. -/
theorem neg_bierFan_cones_eq_posRadialBierCones {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K) :
    ((bierFan hK).mapEquiv (LinearEquiv.neg ℝ :
        ConvexBody.zeroSumSubspace n ≃ₗ[ℝ] ConvexBody.zeroSumSubspace n)).cones =
      {C | ∃ σ ∈ bierSphere K, C = radialSimplexCone stdCircuit σ.toLeft σ.toRight} ∪ {⊥} := by
  have hm (S T : Finset (Fin n)) :
      PointedCone.map
        ((LinearEquiv.neg ℝ : ConvexBody.zeroSumSubspace n ≃ₗ[ℝ] ConvexBody.zeroSumSubspace n) :
          ConvexBody.zeroSumSubspace n →ₗ[ℝ] ConvexBody.zeroSumSubspace n)
        (radialSimplexCone (-stdCircuit) S T) = radialSimplexCone stdCircuit S T := by
    rw [radialSimplexCone_neg_eq, radialSimplexCone_def, bierSimplex_def, hull_convexHull]
    simp only [PointedCone.map, Submodule.map_span]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_union, Finset.mem_coe]
    constructor
    · rintro ⟨_, (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩), rfl⟩
      · exact .inl ⟨i, hi, by simp⟩
      · exact .inr ⟨j, hj, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨_, .inl ⟨i, hi, rfl⟩, by simp⟩
      · exact ⟨_, .inr ⟨j, hj, rfl⟩, rfl⟩
  ext C; rw [Convex.PolyhedralFan.mem_mapEquiv_cones, bierFan_cones_eq_negRadialBierCones hK,
    negRadialBierCones_def]
  constructor
  · rintro ⟨_, (⟨σ, hσ, rfl⟩ | rfl), rfl⟩
    · exact .inl ⟨σ, hσ, hm _ _⟩
    · exact .inr (by simp [PointedCone.map])
  · rintro (⟨σ, hσ, rfl⟩ | rfl)
    · exact ⟨_, .inl ⟨σ, hσ, rfl⟩, hm _ _⟩
    · exact ⟨⊥, .inr rfl, by simp [PointedCone.map]⟩

end PropCoincidence

end Papers.arxiv_2108_00618
