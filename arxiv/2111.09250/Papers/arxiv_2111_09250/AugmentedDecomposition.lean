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


public import Papers.arxiv_2111_09250.AugmentedFibers

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Permissible Augmented Ribbon Decomposition (`psdness.tex` §6.3)

Full permissible augmented decomposition (`augmented_ribbon_decomposition`, `psdness.tex:596-616`)
and trivial/nontrivial split of `augDecompF 0` (`augDecompF_zero_split`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Full permissible augmented decomposition (`psdness.tex:596-616`) -/

/-- Helper: `R.midSkeleton.midEdges = R.midEdges`. -/
private lemma midSkeleton_midEdges {n : ℕ} (R : Ribbon n) :
    R.midSkeleton.midEdges = R.midEdges := by
  rw [← R.midSkeleton_isMidSkeleton.2]
  ext e; simp [Ribbon.edgeSupport_eq]

/-- Helper: conjugate-and-insert-`π` identity used when grouping fiber products. -/
private lemma insert_pi_halfScale {n d : ℕ} {p : ℝ} (hp1 : p < 1) (ω : NonDiagEdge n → Bool)
    (A B : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (hconj : halfScaleMatInv n d p * A * halfScaleMatInv n d p = B)
    (hpiL : indepProjMatrix n d ω * B = B) (hpiR : B * indepProjMatrix n d ω = B) :
    A = indepProjMatrix n d ω * halfScaleMat n d p * B *
      (halfScaleMat n d p * indepProjMatrix n d ω) := by
  have hcomm : indepProjMatrix n d ω * halfScaleMat n d p =
      halfScaleMat n d p * indepProjMatrix n d ω := by
    rw [(halfScaleMat_mul_indepProj hp1 ω).1, (halfScaleMat_mul_indepProj hp1 ω).2]
  calc A = halfScaleMat n d p * (halfScaleMatInv n d p * A * halfScaleMatInv n d p) *
          halfScaleMat n d p := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, halfScaleMat_mul_inv hp1, Matrix.one_mul,
          Matrix.mul_assoc, halfScaleMatInv_mul hp1, Matrix.mul_one]
    _ = halfScaleMat n d p * B * halfScaleMat n d p := by rw [hconj]
    _ = halfScaleMat n d p * (indepProjMatrix n d ω * B * indepProjMatrix n d ω) *
          halfScaleMat n d p := by rw [hpiL, hpiR]
    _ = (halfScaleMat n d p * indepProjMatrix n d ω) * B *
          (indepProjMatrix n d ω * halfScaleMat n d p) := by simp only [Matrix.mul_assoc]
    _ = indepProjMatrix n d ω * halfScaleMat n d p * B *
          (halfScaleMat n d p * indepProjMatrix n d ω) := by rw [hcomm]

/-- Recursive predicate for valid mid-skeleton chains of length `j`. -/
@[expose] def IsValidMidIntChainSk (n d D_V C : ℕ) :
    ℕ → List (Ribbon n × Ribbon n) → Ribbon n → Prop
  | 0, pairs, T₀ =>
      pairs = [] ∧ T₀ ∈ validMiddleMidSkeletons n d D_V ∧ T₀.midEdges.card ≤ T₀.V.card + C * d
  | j + 1, pairs, T₀ =>
      ∃ G₀ G'₀ rest₀, pairs = (G₀, G'₀) :: rest₀ ∧
        IsValidMidIntChainSk n d D_V C j rest₀ T₀ ∧
        G₀ ∈ validLeftMidSkeletons n d D_V ∧ G'₀ ∈ validLeftMidSkeletons n d D_V ∧
        IsMiddleIntersectionRibbon G₀ (chainRibbon rest₀ T₀) G'₀ ∧
        properVertsList (G₀ :: rest₀.map Prod.fst) ≤ D_V ∧
        properVertsList (G'₀ :: rest₀.map Prod.snd) ≤ D_V ∧
        G₀.midEdges.card ≤ G₀.V.card + C * d ∧ G'₀.midEdges.card ≤ G'₀.V.card + C * d

/-- Depth-zero equation for `IsValidMidIntChainSk`. -/
theorem isValidMidIntChainSk_zero {n d D_V C : ℕ} (pairs : List (Ribbon n × Ribbon n))
    (T₀ : Ribbon n) :
    IsValidMidIntChainSk n d D_V C 0 pairs T₀ ↔
      pairs = [] ∧ T₀ ∈ validMiddleMidSkeletons n d D_V ∧ T₀.midEdges.card ≤ T₀.V.card + C * d :=
  Iff.rfl

/-- Successor-depth equation for `IsValidMidIntChainSk`. -/
theorem isValidMidIntChainSk_succ {n d D_V C j : ℕ} (pairs : List (Ribbon n × Ribbon n))
    (T₀ : Ribbon n) :
    IsValidMidIntChainSk n d D_V C (j + 1) pairs T₀ ↔
      ∃ G₀ G'₀ rest₀, pairs = (G₀, G'₀) :: rest₀ ∧ IsValidMidIntChainSk n d D_V C j rest₀ T₀ ∧
        G₀ ∈ validLeftMidSkeletons n d D_V ∧ G'₀ ∈ validLeftMidSkeletons n d D_V ∧
        IsMiddleIntersectionRibbon G₀ (chainRibbon rest₀ T₀) G'₀ ∧
        properVertsList (G₀ :: rest₀.map Prod.fst) ≤ D_V ∧
        properVertsList (G'₀ :: rest₀.map Prod.snd) ≤ D_V ∧
        G₀.midEdges.card ≤ G₀.V.card + C * d ∧ G'₀.midEdges.card ≤ G'₀.V.card + C * d := Iff.rfl

/-- Finite set of all valid mid-skeleton chains of length `j`. -/
@[expose] noncomputable def validMidIntChainsSk (n d D_V C : ℕ) :
    ℕ → Finset (List (Ribbon n × Ribbon n) × Ribbon n)
  | 0 => by
      classical
      exact ((validMiddleMidSkeletons n d D_V).filter fun T₀ ↦
        T₀.midEdges.card ≤ T₀.V.card + C * d).image fun T₀ ↦ ([], T₀)
  | j + 1 => by
      classical
      let prev := validMidIntChainsSk n d D_V C j
      let lefts := validLeftMidSkeletons n d D_V
      let step := ((lefts ×ˢ lefts) ×ˢ prev).filter fun x ↦
        IsMiddleIntersectionRibbon x.1.1 (chainRibbon x.2.1 x.2.2) x.1.2 ∧
        properVertsList (x.1.1 :: x.2.1.map Prod.fst) ≤ D_V ∧
        properVertsList (x.1.2 :: x.2.1.map Prod.snd) ≤ D_V ∧
        x.1.1.midEdges.card ≤ x.1.1.V.card + C * d ∧
        x.1.2.midEdges.card ≤ x.1.2.V.card + C * d
      exact step.image fun x ↦ ((x.1.1, x.1.2) :: x.2.1, x.2.2)

/-- Depth-zero formula for `validMidIntChainsSk`. -/
theorem validMidIntChainsSk_zero (n d D_V C : ℕ) :
    validMidIntChainsSk n d D_V C 0 =
      @Finset.image _ _ (Classical.decEq _) (fun T₀ ↦ ([], T₀))
        ((validMiddleMidSkeletons n d D_V).filter fun T₀ ↦
          T₀.midEdges.card ≤ T₀.V.card + C * d) := by
  classical ext c; simp [validMidIntChainsSk]

/-- Membership in `validMidIntChainsSk` equals `IsValidMidIntChainSk`. -/
theorem mem_validMidIntChainsSk {n d D_V C : ℕ} :
    ∀ {j : ℕ} {c : List (Ribbon n × Ribbon n) × Ribbon n},
      c ∈ validMidIntChainsSk n d D_V C j ↔ IsValidMidIntChainSk n d D_V C j c.1 c.2
  | 0, ⟨pairs, T₀⟩ => by
      classical
      simp only [validMidIntChainsSk, IsValidMidIntChainSk, Finset.mem_image, Finset.mem_filter,
        Prod.mk.injEq]
      exact ⟨fun ⟨T', ⟨hTm, hTe⟩, h1, h2⟩ ↦ ⟨h1.symm, h2 ▸ hTm, h2 ▸ hTe⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨T₀, ⟨h2, h3⟩, h1.symm, rfl⟩⟩
  | j + 1, ⟨pairs, T₀⟩ => by
      classical
      simp only [validMidIntChainsSk, IsValidMidIntChainSk, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Prod.mk.injEq, mem_validMidIntChainsSk]
      constructor
      · rintro ⟨⟨⟨G₀, G'₀⟩, ⟨rest₀, T'⟩⟩, ⟨⟨⟨hG, hG'⟩, hrest⟩, hmid, hV1, hV2, hE1, hE2⟩, h1, h2⟩
        exact ⟨G₀, G'₀, rest₀, h1.symm, h2 ▸ hrest, hG, hG', h2 ▸ hmid, hV1, hV2, hE1, hE2⟩
      · rintro ⟨G₀, G'₀, rest₀, hEq, hrest, hG, hG', hmid, hV1, hV2, hE1, hE2⟩
        exact ⟨((G₀, G'₀), (rest₀, T₀)), ⟨⟨⟨hG, hG'⟩, hrest⟩, hmid, hV1, hV2, hE1, hE2⟩,
          hEq.symm, rfl⟩

/-- Exact characterization of `IsValidMidIntChain` in terms of `IsValidMidIntChainSk` and
per-piece validity. -/
theorem isValidMidIntChain_iff_sk {n d D_V C : ℕ} :
    ∀ {j : ℕ} {pairs : List (Ribbon n × Ribbon n)} {T : Ribbon n},
      IsValidMidIntChain d D_V C j pairs T ↔
        IsValidMidIntChainSk n d D_V C j
            (pairs.map fun p ↦ (p.1.midSkeleton, p.2.midSkeleton)) T.midSkeleton ∧
          T ∈ validMiddleRibbons n d D_V ∧
          ∀ p ∈ pairs, p.1 ∈ validLeftRibbons n d D_V ∧ p.2 ∈ validLeftRibbons n d D_V
  | 0, pairs, T => by
      classical
      simp only [IsValidMidIntChain, IsValidMidIntChainSk, List.map_eq_nil_iff]
      constructor
      · rintro ⟨rfl, hTm, hTe⟩
        have hTv := (Finset.mem_filter.mp (Finset.mem_filter.mp hTm).1).1
        have hTmid := (Finset.mem_filter.mp hTm).2
        have hTp := mem_properRibbonsLe.mp hTv
        have hsk := T.midSkeleton_isMidSkeleton
        refine ⟨⟨rfl, Finset.mem_filter.mpr ⟨mem_properRibbonsLe.mpr
            ⟨hsk.1, hTp.2.1, hTp.2.2.1, hTp.2.2.2⟩, (Ribbon.isMiddle_iff_midSkeleton T).mp hTmid,
            hsk⟩, (midSkeleton_midEdges T).symm ▸ hTe⟩, hTm, fun _ h ↦ (List.not_mem_nil h).elim⟩
      · rintro ⟨⟨rfl, _, hTe⟩, hTm, _⟩
        exact ⟨rfl, hTm, midSkeleton_midEdges T ▸ hTe⟩
  | j + 1, pairs, T => by
      classical
      have hleft_sk : ∀ L ∈ validLeftRibbons n d D_V,
          L.midSkeleton ∈ validLeftMidSkeletons n d D_V := fun _ ↦
        midSkeleton_mem_validLeftMidSkeletons
      have hmid_card : ∀ R : Ribbon n, R.midSkeleton.midEdges.card = R.midEdges.card := fun R ↦ by
        rw [midSkeleton_midEdges]
      constructor
      · rintro ⟨G, G', rest, rfl, hrest, hGm, hG'm, hmid, hV1, hV2, hE1, hE2⟩
        obtain ⟨hrest_sk, hTm, hrest_L⟩ := (isValidMidIntChain_iff_sk (j := j)).mp hrest
        have hGleft := (Finset.mem_filter.mp hGm).2
        have hG'left := (Finset.mem_filter.mp hG'm).2
        have hmid_sk : IsMiddleIntersectionRibbon G.midSkeleton
            (chainRibbon (rest.map fun p ↦ (p.1.midSkeleton, p.2.midSkeleton)) T.midSkeleton)
            G'.midSkeleton := by
          have h1 := (Ribbon.isMiddleIntersection_iff_midSkeleton hGleft.1 hGleft.2.2.1
            hG'left.1 hG'left.2.2.1).mp hmid
          have hVAB := chainRibbon_midSkeleton_VAB rest T
          simpa only [isMiddleIntersectionRibbon_iff, leftIntersectVerts_eq, rightIntersectVerts_eq,
            hVAB.1, hVAB.2.1, hVAB.2.2] using h1
        have hV1_sk : properVertsList
            (G.midSkeleton :: (rest.map fun p ↦ (p.1.midSkeleton, p.2.midSkeleton)).map Prod.fst) ≤
            D_V := by
          have hmap : G.midSkeleton :: (rest.map fun p ↦ (p.1.midSkeleton, p.2.midSkeleton)).map
              Prod.fst = (G :: rest.map Prod.fst).map Ribbon.midSkeleton := by
            simp [List.map_map, Function.comp_def]
          rw [hmap, properVertsList_map_midSkeleton]; exact hV1
        have hV2_sk : properVertsList
            (G'.midSkeleton :: (rest.map fun p ↦ (p.1.midSkeleton, p.2.midSkeleton)).map Prod.snd) ≤
            D_V := by
          have hmap : G'.midSkeleton :: (rest.map fun p ↦ (p.1.midSkeleton, p.2.midSkeleton)).map
              Prod.snd = (G' :: rest.map Prod.snd).map Ribbon.midSkeleton := by
            simp [List.map_map, Function.comp_def]
          rw [hmap, properVertsList_map_midSkeleton]; exact hV2
        refine ⟨⟨G.midSkeleton, G'.midSkeleton, rest.map fun p ↦ (p.1.midSkeleton, p.2.midSkeleton),
          rfl, hrest_sk, hleft_sk G hGm, hleft_sk G' hG'm, hmid_sk, hV1_sk, hV2_sk,
          by rw [hmid_card]; exact hE1, by rw [hmid_card]; exact hE2⟩, hTm, ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hGm, hG'm⟩
        · exact hrest_L p hp'
      · rintro ⟨⟨G₀, G'₀, rest₀, hmap_eq, hrest_sk, _, _, hmid_sk, hV1_sk, hV2_sk, hE1_sk, hE2_sk⟩,
          hTm, hLall⟩
        cases pairs with
        | nil => simp at hmap_eq
        | cons p rest =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmap_eq
          rcases hmap_eq with ⟨⟨hG₀, hG'₀⟩, hrest₀⟩
          subst hG₀; subst hG'₀; subst hrest₀
          obtain ⟨hGm, hG'm⟩ := hLall p (List.mem_cons_self ..)
          have hrest_L : ∀ q ∈ rest, q.1 ∈ validLeftRibbons n d D_V ∧
              q.2 ∈ validLeftRibbons n d D_V :=
            fun q hq ↦ hLall q (List.mem_cons_of_mem _ hq)
          have hrest : IsValidMidIntChain d D_V C j rest T :=
            (isValidMidIntChain_iff_sk (j := j)).mpr ⟨hrest_sk, hTm, hrest_L⟩
          have hGleft := (Finset.mem_filter.mp hGm).2
          have hG'left := (Finset.mem_filter.mp hG'm).2
          have hmid : IsMiddleIntersectionRibbon p.1 (chainRibbon rest T) p.2 := by
            have hVAB := chainRibbon_midSkeleton_VAB rest T
            have h1 : IsMiddleIntersectionRibbon p.1.midSkeleton (chainRibbon rest T)
                p.2.midSkeleton := by
              simpa only [isMiddleIntersectionRibbon_iff, leftIntersectVerts_eq,
                rightIntersectVerts_eq,
                hVAB.1, hVAB.2.1, hVAB.2.2] using hmid_sk
            exact (Ribbon.isMiddleIntersection_iff_midSkeleton hGleft.1 hGleft.2.2.1
              hG'left.1 hG'left.2.2.1).mpr h1
          have hV1 : properVertsList (p.1 :: rest.map Prod.fst) ≤ D_V := by
            rw [← properVertsList_map_midSkeleton]
            have hmap : (p.1 :: rest.map Prod.fst).map Ribbon.midSkeleton =
                p.1.midSkeleton :: (rest.map fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)).map
                  Prod.fst := by simp [List.map_map, Function.comp_def]
            rw [hmap]; exact hV1_sk
          have hV2 : properVertsList (p.2 :: rest.map Prod.snd) ≤ D_V := by
            rw [← properVertsList_map_midSkeleton]
            have hmap : (p.2 :: rest.map Prod.snd).map Ribbon.midSkeleton =
                p.2.midSkeleton :: (rest.map fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)).map
                  Prod.snd := by simp [List.map_map, Function.comp_def]
            rw [hmap]; exact hV2_sk
          exact ⟨p.1, p.2, rest, rfl, hrest, hGm, hG'm, hmid, hV1, hV2,
            by rw [← hmid_card p.1]; exact hE1_sk, by rw [← hmid_card p.2]; exact hE2_sk⟩

/-- Permissible augmented chain matrix associated to a mid-skeleton chain `(pairs₀, T₀)`. -/
@[expose] noncomputable def augChainMat (n d : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    List (Ribbon n × Ribbon n) → Ribbon n → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ
  | [], T₀ =>
      ∑ R ∈ permMiddleOfMidSet T₀,
        (AugRibbon.mFactor p R.toRibbon * ribbonCoeff k p R.toRibbon) • R.subMatrix d p ω
  | (G₀, G'₀) :: rest₀, T₀ =>
      ((AugRibbon.mFactor p G₀ * ribbonCoeff k p G₀) • (augLeftOfMid G₀).subMatrix d p ω) *
        augChainMat n d k p ω rest₀ T₀ *
        ((AugRibbon.mFactor p G'₀ * ribbonCoeff k p G'₀) • (augLeftOfMid G'₀).subMatrix d p ω)ᵀ

/-- Base-case equation for `augChainMat`. -/
theorem augChainMat_nil (n d : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) (T₀ : Ribbon n) :
    augChainMat n d k p ω [] T₀ =
      ∑ R ∈ permMiddleOfMidSet T₀,
        (AugRibbon.mFactor p R.toRibbon * ribbonCoeff k p R.toRibbon) • R.subMatrix d p ω := rfl

/-- Step equation for `augChainMat`. -/
theorem augChainMat_cons (n d : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool)
    (G₀ G'₀ : Ribbon n) (rest₀ : List (Ribbon n × Ribbon n)) (T₀ : Ribbon n) :
    augChainMat n d k p ω ((G₀, G'₀) :: rest₀) T₀ =
      ((AugRibbon.mFactor p G₀ * ribbonCoeff k p G₀) • (augLeftOfMid G₀).subMatrix d p ω) *
        augChainMat n d k p ω rest₀ T₀ *
        ((AugRibbon.mFactor p G'₀ * ribbonCoeff k p G'₀) • (augLeftOfMid G'₀).subMatrix d p ω)ᵀ :=
  rfl

private theorem prod_three_sum_eq {n d : ℕ} {α β γ : Type*} (s₁ : Finset α) (s₂ : Finset β)
    (s₃ : Finset γ) (f : α → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (g : β → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (h : γ → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ) :
    (∑ a ∈ s₁, f a) * (∑ b ∈ s₂, g b) * (∑ c ∈ s₃, h c) =
      ∑ x ∈ (s₁ ×ˢ s₂) ×ˢ s₃, f x.1.1 * g x.1.2 * h x.2 := by
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  trans ∑ c ∈ s₃, ∑ b ∈ s₂, f a * g b * h c
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  · rw [Finset.sum_comm]

/-- Every `augChainMat` on valid mid-skeletons is invariant under left/right multiplication by
`π`. -/
theorem augChainMat_mul_pi {n d : ℕ} (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    ∀ (pairs₀ : List (Ribbon n × Ribbon n)) (T₀ : Ribbon n),
      T₀.IsMidSkeleton → (∀ q ∈ pairs₀, q.1.IsLeft ∧ q.1.IsMidSkeleton ∧
        q.2.IsLeft ∧ q.2.IsMidSkeleton) →
      indepProjMatrix n d ω * augChainMat n d k p ω pairs₀ T₀ =
        augChainMat n d k p ω pairs₀ T₀ ∧
      augChainMat n d k p ω pairs₀ T₀ * indepProjMatrix n d ω =
        augChainMat n d k p ω pairs₀ T₀
  | [], T₀, hTsk, _ => by
      simp only [augChainMat]
      constructor
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        rw [Matrix.mul_smul,
          (AugRibbon.permissible_has_pi (d := d) p
            (mem_permMiddleOfMidSet_isPermissible hTsk hR) ω).1]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        rw [Matrix.smul_mul,
          (AugRibbon.permissible_has_pi (d := d) p
            (mem_permMiddleOfMidSet_isPermissible hTsk hR) ω).2]
  | (G₀, G'₀) :: rest₀, T₀, _, hpair => by
      obtain ⟨hGL, hGsk, hG'L, hG'sk⟩ := hpair (G₀, G'₀) (List.mem_cons_self ..)
      have h1 := (AugRibbon.permissible_has_pi (d := d) p (augLeftOfMid_isPermissible hGL hGsk) ω).1
      have h2 := congrArg Matrix.transpose
        (AugRibbon.permissible_has_pi (d := d) p (augLeftOfMid_isPermissible hG'L hG'sk) ω).1
      rw [Matrix.transpose_mul, indepProjMatrix_transpose] at h2
      simp only [augChainMat]
      constructor
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_smul, h1]
      · rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, h2]

/-- Valid mid-skeleton chains have valid mid-skeleton pieces. -/
theorem isValidMidIntChainSk_pieces {n d D_V C : ℕ} :
    ∀ {j : ℕ} {pairs₀ : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C j pairs₀ T₀ →
      T₀.IsMidSkeleton ∧
        ∀ q ∈ pairs₀, q.1.IsLeft ∧ q.1.IsMidSkeleton ∧ q.2.IsLeft ∧ q.2.IsMidSkeleton
  | 0, _, _, ⟨rfl, hT₀, _⟩ => by
      classical
      exact ⟨(Finset.mem_filter.mp hT₀).2.2, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | j + 1, _, _, ⟨G₀, G'₀, rest₀, rfl, hrest, hG₀, hG'₀, _, _, _, _, _⟩ => by
      classical
      obtain ⟨hTsk, hrest_p⟩ := isValidMidIntChainSk_pieces hrest
      obtain ⟨hGv, hGsk⟩ := Finset.mem_filter.mp hG₀
      obtain ⟨hG'v, hG'sk⟩ := Finset.mem_filter.mp hG'₀
      refine ⟨hTsk, fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨(Finset.mem_filter.mp hGv).2, hGsk, (Finset.mem_filter.mp hG'v).2, hG'sk⟩
      · exact hrest_p q hq'

/-- **Chain-fiber grouping identity**: summing `S_half⁻¹ * (λ_c M_c) * S_half⁻¹` over all valid
middle-intersection chains in the fiber of `(pairs₀, T₀)` equals `augChainMat pairs₀ T₀`. -/
theorem sum_chain_fiber_eq_augChainMat {n d D_V C : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ω : NonDiagEdge n → Bool) :
    ∀ {j : ℕ} {c₀ : List (Ribbon n × Ribbon n) × Ribbon n},
      c₀ ∈ validMidIntChainsSk n d D_V C j →
      ∑ c ∈ @Finset.filter _ (fun c ↦ chainMidSkeleton c.1 c.2 = c₀) (Classical.decPred _)
          (validMidIntChains n d D_V C j),
        halfScaleMatInv n d p * (chainCoeff k p c.1 c.2 • (chainRibbon c.1 c.2).subMatrix d p ω) *
          halfScaleMatInv n d p =
        augChainMat n d k p ω c₀.1 c₀.2
  | 0, ⟨pairs₀, T₀⟩, hc₀ => by
      classical
      obtain ⟨rfl, hT₀, hT₀e⟩ := mem_validMidIntChainsSk.mp hc₀
      have hbij : ∑ c ∈ (validMidIntChains n d D_V C 0).filter
            (fun c ↦ chainMidSkeleton c.1 c.2 = ([], T₀)),
          halfScaleMatInv n d p * (chainCoeff k p c.1 c.2 • (chainRibbon c.1 c.2).subMatrix d p ω) *
            halfScaleMatInv n d p =
        ∑ T ∈ (validMiddleRibbons n d D_V).filter (fun T ↦ T.midSkeleton = T₀),
          halfScaleMatInv n d p * (ribbonCoeff k p T • T.subMatrix d p ω) *
            halfScaleMatInv n d p := by
        refine Finset.sum_bij (fun c _ ↦ c.2) ?_ ?_ ?_ ?_
        · intro ⟨ps, T⟩ hc
          obtain ⟨hcm, hsk⟩ := Finset.mem_filter.mp hc
          obtain ⟨hsk_c, hTm, _⟩ := isValidMidIntChain_iff_sk.mp (mem_validMidIntChains.mp hcm)
          exact Finset.mem_filter.mpr ⟨hTm, congrArg Prod.snd hsk⟩
        · intro ⟨ps₁, T₁⟩ h1 ⟨ps₂, T₂⟩ h2 hT
          obtain ⟨rfl, _, _⟩ := mem_validMidIntChains.mp (Finset.mem_filter.mp h1).1
          obtain ⟨rfl, _, _⟩ := mem_validMidIntChains.mp (Finset.mem_filter.mp h2).1
          exact Prod.ext rfl hT
        · intro T hT
          obtain ⟨hTm, hTsk⟩ := Finset.mem_filter.mp hT
          have hTe : T.midEdges.card ≤ T.V.card + C * d := by
            have hV : T.V = T₀.V := by have := congrArg Ribbon.V hTsk; exact this
            rw [← midSkeleton_midEdges T, hTsk, hV]; exact hT₀e
          exact ⟨([], T), Finset.mem_filter.mpr ⟨mem_validMidIntChains.mpr ⟨rfl, hTm, hTe⟩,
            Prod.ext rfl hTsk⟩, rfl⟩
        · intro ⟨ps, T⟩ hc
          obtain ⟨rfl, _, _⟩ := mem_validMidIntChains.mp (Finset.mem_filter.mp hc).1
          rfl
      exact (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl).trans
        (hbij.trans ((Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl).trans
          (sum_middle_fiber_eq_aug hp0 hp1 hT₀ ω)))
  | j + 1, ⟨pairs₀, T₀⟩, hc₀ => by
      classical
      obtain ⟨G₀, G'₀, rest₀, rfl, hrest_sk, hG₀, hG'₀, hmid_sk, hV1_sk, hV2_sk, hE1_sk, hE2_sk⟩ :=
        mem_validMidIntChainsSk.mp hc₀
      let fibG := (validLeftRibbons n d D_V).filter (fun G ↦ G.midSkeleton = G₀)
      let fibG' := (validLeftRibbons n d D_V).filter (fun G' ↦ G'.midSkeleton = G'₀)
      let fibRest := (validMidIntChains n d D_V C j).filter
        (fun c ↦ chainMidSkeleton c.1 c.2 = (rest₀, T₀))
      have hih := sum_chain_fiber_eq_augChainMat (n := n) (d := d) (D_V := D_V) (C := C) (k := k)
        hp0 hp1 ω (j := j) (c₀ := (rest₀, T₀)) (mem_validMidIntChainsSk.mpr hrest_sk)
      have hpieces := isValidMidIntChainSk_pieces hrest_sk
      have hpi_rest := augChainMat_mul_pi (d := d) k p ω rest₀ T₀ hpieces.1 hpieces.2
      have hraw : ∑ c ∈ (validMidIntChains n d D_V C (j + 1)).filter
            (fun c ↦ chainMidSkeleton c.1 c.2 = ((G₀, G'₀) :: rest₀, T₀)),
          halfScaleMatInv n d p *
            (chainCoeff k p c.1 c.2 • (chainRibbon c.1 c.2).subMatrix d p ω) *
            halfScaleMatInv n d p =
        (∑ G ∈ fibG, halfScaleMatInv n d p * (ribbonCoeff k p G • G.subMatrix d p ω)) *
        (∑ c ∈ fibRest,
          chainCoeff k p c.1 c.2 • (chainRibbon c.1 c.2).subMatrix d p ω) *
        (∑ G' ∈ fibG', (ribbonCoeff k p G' • (G'.subMatrix d p ω)ᵀ) *
          halfScaleMatInv n d p) := by
        rw [prod_three_sum_eq]
        refine Finset.sum_bij (fun c _ ↦ match c.1 with
          | [] => ((T₀, ([], T₀)), T₀)
          | (G, G') :: rest => ((G, (rest, c.2)), G')) ?_ ?_ ?_ ?_
        · intro ⟨ps, T⟩ hc
          obtain ⟨hcm, hsk⟩ := Finset.mem_filter.mp hc
          obtain ⟨G, G', rest, rfl, hrest, hGm, hG'm, _, _, _, _, _⟩ :=
            mem_validMidIntChains.mp hcm
          simp only [chainMidSkeleton_eq, List.map_cons, Prod.mk.injEq, List.cons.injEq] at hsk
          exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hGm, hsk.1.1.1⟩, Finset.mem_filter.mpr
              ⟨mem_validMidIntChains.mpr hrest, Prod.ext hsk.1.2 hsk.2⟩⟩,
            Finset.mem_filter.mpr ⟨hG'm, hsk.1.1.2⟩⟩
        · intro ⟨ps₁, T₁⟩ h1 ⟨ps₂, T₂⟩ h2 hEq
          obtain ⟨G₁, G'₁, rest₁, rfl, _⟩ := mem_validMidIntChains.mp (Finset.mem_filter.mp h1).1
          obtain ⟨G₂, G'₂, rest₂, rfl, _⟩ := mem_validMidIntChains.mp (Finset.mem_filter.mp h2).1
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨⟨rfl, rfl, rfl⟩, rfl⟩; rfl
        · intro ⟨⟨G, ⟨rest, T⟩⟩, G'⟩ hx
          obtain ⟨hx1, hG'm⟩ := Finset.mem_product.mp hx
          obtain ⟨hGm, hrm⟩ := Finset.mem_product.mp hx1
          obtain ⟨hGv, hGsk⟩ := Finset.mem_filter.mp hGm
          obtain ⟨hG'v, hG'sk⟩ := Finset.mem_filter.mp hG'm
          obtain ⟨hrv, hrsk⟩ := Finset.mem_filter.mp hrm
          obtain ⟨_, hTm, hrest_L⟩ :=
            isValidMidIntChain_iff_sk.mp (mem_validMidIntChains.mp hrv)
          have hchain_sk : IsValidMidIntChainSk n d D_V C (j + 1)
              (((G, G') :: rest).map fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)) T.midSkeleton := by
            have h1 : rest.map (fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)) = rest₀ :=
              congrArg Prod.fst hrsk
            have h2 : T.midSkeleton = T₀ := congrArg Prod.snd hrsk
            rw [List.map_cons, hGsk, hG'sk, h1, h2]
            exact ⟨G₀, G'₀, rest₀, rfl, hrest_sk, hG₀, hG'₀, hmid_sk, hV1_sk, hV2_sk,
              hE1_sk, hE2_sk⟩
          have hvalid : IsValidMidIntChain d D_V C (j + 1) ((G, G') :: rest) T :=
            isValidMidIntChain_iff_sk.mpr ⟨hchain_sk, hTm, fun q hq ↦ by
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨hGv, hG'v⟩
              · exact hrest_L q hq'⟩
          exact ⟨((G, G') :: rest, T), Finset.mem_filter.mpr
            ⟨mem_validMidIntChains.mpr hvalid, by
              have h1 : rest.map (fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)) = rest₀ :=
                congrArg Prod.fst hrsk
              have h2 : T.midSkeleton = T₀ := congrArg Prod.snd hrsk
              exact Prod.ext
                (by simp only [chainMidSkeleton_eq, List.map_cons, hGsk, hG'sk, h1]) h2⟩, rfl⟩
        · intro ⟨ps, T⟩ hc
          obtain ⟨G, G', rest, rfl, _, hGm, hG'm, hmid, _, _, _, _⟩ :=
            mem_validMidIntChains.mp (Finset.mem_filter.mp hc).1
          have hGB : G.B.card ≤ d := (mem_properRibbonsLe.mp (Finset.mem_filter.mp hGm).1).2.2.1
          have hG'B : G'.B.card ≤ d := (mem_properRibbonsLe.mp (Finset.mem_filter.mp hG'm).1).2.2.1
          have hsub : (chainRibbon ((G, G') :: rest) T).subMatrix d p ω =
              G.subMatrix d p ω * (chainRibbon rest T).subMatrix d p ω *
                (G'.subMatrix d p ω)ᵀ := by
            have h1 := Ribbon.subMatrix_mul_eq_comp p G (chainRibbon rest T) hmid.2.2.1 hGB ω
            have h2 := Ribbon.subMatrix_mul_eq_comp p (G.comp (chainRibbon rest T) hmid.2.2.1)
              G'.transpose hmid.2.2.2.1 (hmid.2.2.2.1.symm ▸ hG'B) ω
            rw [h1, ← Ribbon.subMatrix_transpose, h2]
            rfl
          simp only [chainCoeff_cons, hsub, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul,
            Matrix.mul_assoc]
          congr 1; ring
      refine (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl).trans (hraw.trans ?_)
      have hmid_ins := insert_pi_halfScale hp1 ω
        (∑ c ∈ fibRest, chainCoeff k p c.1 c.2 • (chainRibbon c.1 c.2).subMatrix d p ω)
        (augChainMat n d k p ω rest₀ T₀)
        (by rw [Finset.mul_sum, Finset.sum_mul]
            exact (Finset.sum_congr (by ext; simp [fibRest]) fun _ _ ↦ rfl).trans hih)
        hpi_rest.1 hpi_rest.2
      rw [hmid_ins]
      have hL := sum_left_fiber_eq_aug (d := d) (D_V := D_V) (k := k) hp0 hp1 hG₀ ω
      have hR := sum_left_fiber_transpose_eq_aug (d := d) (D_V := D_V) (k := k) hp0 hp1 hG'₀ ω
      simp only [augChainMat, fibG, fibG', ← hL, ← hR, Finset.sum_mul, Finset.mul_sum,
        Matrix.mul_assoc]

/-- Permissible augmented middle-intersection matrix `F_j^{aug}` (`psdness.tex:603`). -/
@[expose] noncomputable def augDecompF (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ c₀ ∈ validMidIntChainsSk n d D_V C j, augChainMat n d k p ω c₀.1 c₀.2

/-- Sum formula for `augDecompF`. -/
theorem augDecompF_eq_sum (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augDecompF n d D_V C j k p ω =
      ∑ c₀ ∈ validMidIntChainsSk n d D_V C j, augChainMat n d k p ω c₀.1 c₀.2 := rfl

/-- `augDecompF j` is invariant under left/right multiplication by `π`. -/
theorem augDecompF_mul_pi (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    indepProjMatrix n d ω * augDecompF n d D_V C j k p ω = augDecompF n d D_V C j k p ω ∧
    augDecompF n d D_V C j k p ω * indepProjMatrix n d ω = augDecompF n d D_V C j k p ω := by
  classical
  unfold augDecompF
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₀ hc₀ ↦ ?_
    have hp := isValidMidIntChainSk_pieces (mem_validMidIntChainsSk.mp hc₀)
    exact (augChainMat_mul_pi k p ω c₀.1 c₀.2 hp.1 hp.2).1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₀ hc₀ ↦ ?_
    have hp := isValidMidIntChainSk_pieces (mem_validMidIntChainsSk.mp hc₀)
    exact (augChainMat_mul_pi k p ω c₀.1 c₀.2 hp.1 hp.2).2

/-- `S_half⁻¹ * decompF j * S_half⁻¹ = augDecompF j`. -/
theorem halfScale_decompF_eq_aug {n d D_V C j : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ω : NonDiagEdge n → Bool) :
    halfScaleMatInv n d p * decompF n d D_V C j k p ω * halfScaleMatInv n d p =
      augDecompF n d D_V C j k p ω := by
  classical
  unfold augDecompF; simp only [decompF_eq]
  rw [Finset.mul_sum, Finset.sum_mul]
  have hmaps : ∀ c ∈ validMidIntChains n d D_V C j,
      chainMidSkeleton c.1 c.2 ∈ validMidIntChainsSk n d D_V C j := fun c hc ↦
    mem_validMidIntChainsSk.mpr (isValidMidIntChain_iff_sk.mp (mem_validMidIntChains.mp hc)).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun c₀ hc₀ ↦
    (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl).trans
      (sum_chain_fiber_eq_augChainMat hp0 hp1 ω hc₀)

/-- Grouping identity for any predicate on `(L, c, L')` depending only on mid-skeletons. -/
private theorem halfScale_triple_sum_eq_aug {n d D_V C j : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ω : NonDiagEdge n → Bool)
    (P : Ribbon n → List (Ribbon n × Ribbon n) × Ribbon n → Ribbon n → Prop)
    [DecidablePred fun x : (Ribbon n × (List (Ribbon n × Ribbon n) × Ribbon n)) × Ribbon n ↦
      P x.1.1 x.1.2 x.2]
    (hP : ∀ L c L', P L c L' ↔ P L.midSkeleton (chainMidSkeleton c.1 c.2) L'.midSkeleton) :
    halfScaleMatInv n d p *
      (∑ x ∈ (((validLeftRibbons n d D_V ×ˢ validMidIntChains n d D_V C j) ×ˢ
          validLeftRibbons n d D_V).filter fun x ↦ P x.1.1 x.1.2 x.2),
        (ribbonCoeff k p x.1.1 * chainCoeff k p x.1.2.1 x.1.2.2 * ribbonCoeff k p x.2) •
          (x.1.1.subMatrix d p ω * (chainRibbon x.1.2.1 x.1.2.2).subMatrix d p ω *
            (x.2.subMatrix d p ω)ᵀ)) *
      halfScaleMatInv n d p =
    ∑ x₀ ∈ (((validLeftMidSkeletons n d D_V ×ˢ validMidIntChainsSk n d D_V C j) ×ˢ
        validLeftMidSkeletons n d D_V).filter fun x₀ ↦ P x₀.1.1 x₀.1.2 x₀.2),
      ((AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) •
          (augLeftOfMid x₀.1.1).subMatrix d p ω) *
        augChainMat n d k p ω x₀.1.2.1 x₀.1.2.2 *
        ((AugRibbon.mFactor p x₀.2 * ribbonCoeff k p x₀.2) •
          (augLeftOfMid x₀.2).subMatrix d p ω)ᵀ := by
  classical
  rw [Finset.mul_sum, Finset.sum_mul]
  let skMap : (Ribbon n × (List (Ribbon n × Ribbon n) × Ribbon n)) × Ribbon n →
      (Ribbon n × (List (Ribbon n × Ribbon n) × Ribbon n)) × Ribbon n :=
    fun x ↦ ((x.1.1.midSkeleton, chainMidSkeleton x.1.2.1 x.1.2.2), x.2.midSkeleton)
  have hLsk : ∀ L ∈ validLeftRibbons n d D_V,
      L.midSkeleton ∈ validLeftMidSkeletons n d D_V := fun _ ↦
    midSkeleton_mem_validLeftMidSkeletons
  have hmaps : ∀ x ∈ (((validLeftRibbons n d D_V ×ˢ validMidIntChains n d D_V C j) ×ˢ
        validLeftRibbons n d D_V).filter fun x ↦ P x.1.1 x.1.2 x.2),
      skMap x ∈ (((validLeftMidSkeletons n d D_V ×ˢ validMidIntChainsSk n d D_V C j) ×ˢ
        validLeftMidSkeletons n d D_V).filter fun x₀ ↦ P x₀.1.1 x₀.1.2 x₀.2) := by
    intro ⟨⟨L, c⟩, L'⟩ hx
    obtain ⟨hprod, hPx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hLc, hL'm⟩ := Finset.mem_product.mp hprod
    obtain ⟨hLm, hcm⟩ := Finset.mem_product.mp hLc
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨hLsk L hLm, mem_validMidIntChainsSk.mpr
        (isValidMidIntChain_iff_sk.mp (mem_validMidIntChains.mp hcm)).1⟩,
      hLsk L' hL'm⟩, (hP L c L').mp hPx⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨⟨L₀, c₀⟩, L'₀⟩ hx₀ ↦ ?_
  obtain ⟨hprod₀, hPx₀⟩ := Finset.mem_filter.mp hx₀
  obtain ⟨hLc₀, hL'₀m⟩ := Finset.mem_product.mp hprod₀
  obtain ⟨hL₀m, hc₀m⟩ := Finset.mem_product.mp hLc₀
  let fibL := (validLeftRibbons n d D_V).filter (fun L ↦ L.midSkeleton = L₀)
  let fibC := (validMidIntChains n d D_V C j).filter
    (fun c ↦ chainMidSkeleton c.1 c.2 = c₀)
  let fibL' := (validLeftRibbons n d D_V).filter (fun L' ↦ L'.midSkeleton = L'₀)
  have hfib_eq : (((validLeftRibbons n d D_V ×ˢ validMidIntChains n d D_V C j) ×ˢ
        validLeftRibbons n d D_V).filter fun x ↦ P x.1.1 x.1.2 x.2).filter
        (fun x ↦ skMap x = ((L₀, c₀), L'₀)) =
      (fibL ×ˢ fibC) ×ˢ fibL' := by
    ext ⟨⟨L, c⟩, L'⟩
    simp only [Finset.mem_filter, Finset.mem_product, skMap, Prod.mk.injEq, fibL, fibC, fibL']
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, ⟨h4, h5⟩, h6⟩
      exact ⟨⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩, ⟨h3, h6⟩⟩
    · rintro ⟨⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩, ⟨h3, h6⟩⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, (hP L c L').mpr (by rw [h4, h5, h6]; exact hPx₀)⟩, ⟨h4, h5⟩, h6⟩
  rw [hfib_eq]
  have hraw : ∑ x ∈ (fibL ×ˢ fibC) ×ˢ fibL',
        halfScaleMatInv n d p *
          ((ribbonCoeff k p x.1.1 * chainCoeff k p x.1.2.1 x.1.2.2 * ribbonCoeff k p x.2) •
            (x.1.1.subMatrix d p ω * (chainRibbon x.1.2.1 x.1.2.2).subMatrix d p ω *
              (x.2.subMatrix d p ω)ᵀ)) *
          halfScaleMatInv n d p =
      (∑ L ∈ fibL, halfScaleMatInv n d p * (ribbonCoeff k p L • L.subMatrix d p ω)) *
      (∑ c ∈ fibC, chainCoeff k p c.1 c.2 • (chainRibbon c.1 c.2).subMatrix d p ω) *
      (∑ L' ∈ fibL', (ribbonCoeff k p L' • (L'.subMatrix d p ω)ᵀ) *
        halfScaleMatInv n d p) := by
    rw [prod_three_sum_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1; ring
  rw [hraw]
  have hch := sum_chain_fiber_eq_augChainMat (d := d) (D_V := D_V) (C := C) (k := k)
    hp0 hp1 ω hc₀m
  have hpcs := isValidMidIntChainSk_pieces (mem_validMidIntChainsSk.mp hc₀m)
  have hpi_c := augChainMat_mul_pi (d := d) k p ω c₀.1 c₀.2 hpcs.1 hpcs.2
  have hmid_ins := insert_pi_halfScale hp1 ω
    (∑ c ∈ fibC, chainCoeff k p c.1 c.2 • (chainRibbon c.1 c.2).subMatrix d p ω)
    (augChainMat n d k p ω c₀.1 c₀.2)
    (by rw [Finset.mul_sum, Finset.sum_mul]
        exact (Finset.sum_congr (by ext; simp [fibC]) fun _ _ ↦ rfl).trans hch)
    hpi_c.1 hpi_c.2
  rw [hmid_ins, ← sum_left_fiber_eq_aug hp0 hp1 hL₀m ω,
    ← sum_left_fiber_transpose_eq_aug hp0 hp1 hL'₀m ω]
  simp only [fibL, fibL', Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]

/-- Permissible augmented too-many-vertices truncation error at depth `j`. -/
@[expose] noncomputable def augTVert (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ x₀ ∈ @Finset.filter _ (fun x₀ ↦
      x₀.1.1.B = (chainRibbon x₀.1.2.1 x₀.1.2.2).A ∧
      (chainRibbon x₀.1.2.1 x₀.1.2.2).B = x₀.2.B ∧
      (D_V < properVertsWith x₀.1.1 (x₀.1.2.1.map Prod.fst) ∨
        D_V < properVertsWith x₀.2 (x₀.1.2.1.map Prod.snd))) (Classical.decPred _)
      ((validLeftMidSkeletons n d D_V ×ˢ validMidIntChainsSk n d D_V C j) ×ˢ
        validLeftMidSkeletons n d D_V),
    ((AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) •
        (augLeftOfMid x₀.1.1).subMatrix d p ω) *
      augChainMat n d k p ω x₀.1.2.1 x₀.1.2.2 *
      ((AugRibbon.mFactor p x₀.2 * ribbonCoeff k p x₀.2) •
        (augLeftOfMid x₀.2).subMatrix d p ω)ᵀ

/-- Permissible augmented initial vertex-truncation error (`T_vert_init`). -/
@[expose] noncomputable def augTVertInit (n d D_V : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ x₀ ∈ @Finset.filter _ (fun x₀ ↦
      IsProperlyComposableTriple x₀.1.1 x₀.1.2 x₀.2 ∧ D_V < (x₀.1.1.V ∪ x₀.1.2.V ∪ x₀.2.V).card)
      (Classical.decPred _)
      ((validLeftMidSkeletons n d D_V ×ˢ validMiddleMidSkeletons n d D_V) ×ˢ
        validLeftMidSkeletons n d D_V),
    ((AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) •
        (augLeftOfMid x₀.1.1).subMatrix d p ω) *
      augChainMat n d k p ω [] x₀.1.2 *
      ((AugRibbon.mFactor p x₀.2 * ribbonCoeff k p x₀.2) •
        (augLeftOfMid x₀.2).subMatrix d p ω)ᵀ

/-- Permissible augmented initial middle-edge truncation error (`T_edge_init`). -/
@[expose] noncomputable def augTEdgeInitAll (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ x₀ ∈ @Finset.filter _ (fun x₀ ↦
      IsProperlyComposableTriple x₀.1.1 x₀.1.2 x₀.2 ∧
      x₀.1.2.V.card + C * d < x₀.1.2.midEdges.card) (Classical.decPred _)
      ((validLeftMidSkeletons n d D_V ×ˢ validMiddleMidSkeletons n d D_V) ×ˢ
        validLeftMidSkeletons n d D_V),
    ((AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) •
        (augLeftOfMid x₀.1.1).subMatrix d p ω) *
      augChainMat n d k p ω [] x₀.1.2 *
      ((AugRibbon.mFactor p x₀.2 * ribbonCoeff k p x₀.2) •
        (augLeftOfMid x₀.2).subMatrix d p ω)ᵀ

/-- Permissible augmented intersection-edge truncation error at depth `j`. -/
@[expose] noncomputable def augTEdgeStep (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ x₀ ∈ @Finset.filter _ (fun x₀ ↦
      IsMiddleIntersectionRibbon x₀.1.2.1 (chainRibbon x₀.2.1 x₀.2.2) x₀.1.2.2 ∧
      IsProperlyComposableTriple x₀.1.1.1 (chainRibbon ((x₀.1.2.1, x₀.1.2.2) :: x₀.2.1) x₀.2.2)
        x₀.1.1.2 ∧
      properVertsWith x₀.1.1.1 (x₀.1.2.1 :: x₀.2.1.map Prod.fst) ≤ D_V ∧
      properVertsWith x₀.1.1.2 (x₀.1.2.2 :: x₀.2.1.map Prod.snd) ≤ D_V ∧
      (x₀.1.2.1.V.card + C * d < x₀.1.2.1.midEdges.card ∨
        x₀.1.2.2.V.card + C * d < x₀.1.2.2.midEdges.card)) (Classical.decPred _)
      (((validLeftMidSkeletons n d D_V ×ˢ validLeftMidSkeletons n d D_V) ×ˢ
        (validLeftMidSkeletons n d D_V ×ˢ validLeftMidSkeletons n d D_V)) ×ˢ
        validMidIntChainsSk n d D_V C j),
    ((AugRibbon.mFactor p x₀.1.1.1 * ribbonCoeff k p x₀.1.1.1) •
        (augLeftOfMid x₀.1.1.1).subMatrix d p ω) *
      augChainMat n d k p ω ((x₀.1.2.1, x₀.1.2.2) :: x₀.2.1) x₀.2.2 *
      ((AugRibbon.mFactor p x₀.1.1.2 * ribbonCoeff k p x₀.1.1.2) •
        (augLeftOfMid x₀.1.1.2).subMatrix d p ω)ᵀ

/-- Total permissible augmented vertex-truncation error. -/
@[expose] noncomputable def augTruncErrorVerts (n d D_V C : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  -augTVertInit n d D_V k p ω +
    ∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω

/-- Sum formula for `augTruncErrorVerts`. -/
theorem augTruncErrorVerts_eq (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augTruncErrorVerts n d D_V C k p ω = -augTVertInit n d D_V k p ω +
      ∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω := rfl

/-- Total permissible augmented edge-truncation error. -/
@[expose] noncomputable def augTruncErrorEdges (n d D_V C : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  augTEdgeInitAll n d D_V C k p ω +
    ∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ (j + 1)) • augTEdgeStep n d D_V C j k p ω

/-- Sum formula for `augTruncErrorEdges`. -/
theorem augTruncErrorEdges_eq (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augTruncErrorEdges n d D_V C k p ω = augTEdgeInitAll n d D_V C k p ω +
      ∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ (j + 1)) • augTEdgeStep n d D_V C j k p ω := rfl

/-- Sum formula for `augTVert`. -/
theorem augTVert_eq (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augTVert n d D_V C j k p ω =
      ∑ x₀ ∈ @Finset.filter _ (fun x₀ ↦
          x₀.1.1.B = (chainRibbon x₀.1.2.1 x₀.1.2.2).A ∧
          (chainRibbon x₀.1.2.1 x₀.1.2.2).B = x₀.2.B ∧
          (D_V < properVertsWith x₀.1.1 (x₀.1.2.1.map Prod.fst) ∨
            D_V < properVertsWith x₀.2 (x₀.1.2.1.map Prod.snd))) (Classical.decPred _)
          ((validLeftMidSkeletons n d D_V ×ˢ validMidIntChainsSk n d D_V C j) ×ˢ
            validLeftMidSkeletons n d D_V),
        ((AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) •
            (augLeftOfMid x₀.1.1).subMatrix d p ω) * augChainMat n d k p ω x₀.1.2.1 x₀.1.2.2 *
          ((AugRibbon.mFactor p x₀.2 * ribbonCoeff k p x₀.2) •
            (augLeftOfMid x₀.2).subMatrix d p ω)ᵀ := by
  classical unfold augTVert; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Sum formula for `augTVertInit`. -/
theorem augTVertInit_eq (n d D_V : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augTVertInit n d D_V k p ω =
      ∑ x₀ ∈ @Finset.filter _ (fun x₀ ↦
          IsProperlyComposableTriple x₀.1.1 x₀.1.2 x₀.2 ∧
          D_V < (x₀.1.1.V ∪ x₀.1.2.V ∪ x₀.2.V).card) (Classical.decPred _)
          ((validLeftMidSkeletons n d D_V ×ˢ validMiddleMidSkeletons n d D_V) ×ˢ
            validLeftMidSkeletons n d D_V),
        ((AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) •
            (augLeftOfMid x₀.1.1).subMatrix d p ω) * augChainMat n d k p ω [] x₀.1.2 *
          ((AugRibbon.mFactor p x₀.2 * ribbonCoeff k p x₀.2) •
            (augLeftOfMid x₀.2).subMatrix d p ω)ᵀ := by
  classical unfold augTVertInit; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Sum formula for `augTEdgeInitAll`. -/
theorem augTEdgeInitAll_eq (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augTEdgeInitAll n d D_V C k p ω =
      ∑ x₀ ∈ @Finset.filter _ (fun x₀ ↦
          IsProperlyComposableTriple x₀.1.1 x₀.1.2 x₀.2 ∧
          x₀.1.2.V.card + C * d < x₀.1.2.midEdges.card) (Classical.decPred _)
          ((validLeftMidSkeletons n d D_V ×ˢ validMiddleMidSkeletons n d D_V) ×ˢ
            validLeftMidSkeletons n d D_V),
        ((AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) •
            (augLeftOfMid x₀.1.1).subMatrix d p ω) * augChainMat n d k p ω [] x₀.1.2 *
          ((AugRibbon.mFactor p x₀.2 * ribbonCoeff k p x₀.2) •
            (augLeftOfMid x₀.2).subMatrix d p ω)ᵀ := by
  classical unfold augTEdgeInitAll; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Sum formula for `augTEdgeStep`. -/
theorem augTEdgeStep_eq (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augTEdgeStep n d D_V C j k p ω =
      ∑ x₀ ∈ @Finset.filter _ (fun x₀ ↦
          IsMiddleIntersectionRibbon x₀.1.2.1 (chainRibbon x₀.2.1 x₀.2.2) x₀.1.2.2 ∧
          IsProperlyComposableTriple x₀.1.1.1
            (chainRibbon ((x₀.1.2.1, x₀.1.2.2) :: x₀.2.1) x₀.2.2) x₀.1.1.2 ∧
          properVertsWith x₀.1.1.1 (x₀.1.2.1 :: x₀.2.1.map Prod.fst) ≤ D_V ∧
          properVertsWith x₀.1.1.2 (x₀.1.2.2 :: x₀.2.1.map Prod.snd) ≤ D_V ∧
          (x₀.1.2.1.V.card + C * d < x₀.1.2.1.midEdges.card ∨
            x₀.1.2.2.V.card + C * d < x₀.1.2.2.midEdges.card)) (Classical.decPred _)
          (((validLeftMidSkeletons n d D_V ×ˢ validLeftMidSkeletons n d D_V) ×ˢ
            (validLeftMidSkeletons n d D_V ×ˢ validLeftMidSkeletons n d D_V)) ×ˢ
            validMidIntChainsSk n d D_V C j),
        ((AugRibbon.mFactor p x₀.1.1.1 * ribbonCoeff k p x₀.1.1.1) •
            (augLeftOfMid x₀.1.1.1).subMatrix d p ω) *
          augChainMat n d k p ω ((x₀.1.2.1, x₀.1.2.2) :: x₀.2.1) x₀.2.2 *
          ((AugRibbon.mFactor p x₀.1.1.2 * ribbonCoeff k p x₀.1.1.2) •
            (augLeftOfMid x₀.1.1.2).subMatrix d p ω)ᵀ := by
  classical unfold augTEdgeStep; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Helper: grouping identity for `(L, T, L')` sums with arbitrary mid-skeleton-invariant predicate
`P L T L'`. -/
private theorem halfScale_init_triple_eq_aug {n d D_V : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ω : NonDiagEdge n → Bool) (P : Ribbon n → Ribbon n → Ribbon n → Prop)
    [DecidablePred fun x : (Ribbon n × Ribbon n) × Ribbon n ↦ P x.1.1 x.1.2 x.2]
    (hP : ∀ L T L', P L T L' ↔ P L.midSkeleton T.midSkeleton L'.midSkeleton) :
    halfScaleMatInv n d p *
      (∑ x ∈ (((validLeftRibbons n d D_V ×ˢ validMiddleRibbons n d D_V) ×ˢ
          validLeftRibbons n d D_V).filter fun x ↦ P x.1.1 x.1.2 x.2),
        (ribbonCoeff k p x.1.1 * ribbonCoeff k p x.1.2 * ribbonCoeff k p x.2) •
          (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)) *
      halfScaleMatInv n d p =
    ∑ x₀ ∈ (((validLeftMidSkeletons n d D_V ×ˢ validMiddleMidSkeletons n d D_V) ×ˢ
        validLeftMidSkeletons n d D_V).filter fun x₀ ↦ P x₀.1.1 x₀.1.2 x₀.2),
      ((AugRibbon.mFactor p x₀.1.1 * ribbonCoeff k p x₀.1.1) •
          (augLeftOfMid x₀.1.1).subMatrix d p ω) *
        augChainMat n d k p ω [] x₀.1.2 *
        ((AugRibbon.mFactor p x₀.2 * ribbonCoeff k p x₀.2) •
          (augLeftOfMid x₀.2).subMatrix d p ω)ᵀ := by
  classical
  rw [Finset.mul_sum, Finset.sum_mul]
  let skMap : (Ribbon n × Ribbon n) × Ribbon n → (Ribbon n × Ribbon n) × Ribbon n :=
    fun x ↦ ((x.1.1.midSkeleton, x.1.2.midSkeleton), x.2.midSkeleton)
  have hLsk : ∀ L ∈ validLeftRibbons n d D_V,
      L.midSkeleton ∈ validLeftMidSkeletons n d D_V := fun _ ↦
    midSkeleton_mem_validLeftMidSkeletons
  have hTsk : ∀ T ∈ validMiddleRibbons n d D_V,
      T.midSkeleton ∈ validMiddleMidSkeletons n d D_V := fun T hT ↦ by
    have hTp := mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1
    have hTmid := (Finset.mem_filter.mp hT).2
    have hsk := T.midSkeleton_isMidSkeleton
    exact Finset.mem_filter.mpr ⟨mem_properRibbonsLe.mpr ⟨hsk.1, hTp.2.1, hTp.2.2.1, hTp.2.2.2⟩,
      (Ribbon.isMiddle_iff_midSkeleton T).mp hTmid, hsk⟩
  have hmaps : ∀ x ∈ (((validLeftRibbons n d D_V ×ˢ validMiddleRibbons n d D_V) ×ˢ
        validLeftRibbons n d D_V).filter fun x ↦ P x.1.1 x.1.2 x.2),
      skMap x ∈ (((validLeftMidSkeletons n d D_V ×ˢ validMiddleMidSkeletons n d D_V) ×ˢ
        validLeftMidSkeletons n d D_V).filter fun x₀ ↦ P x₀.1.1 x₀.1.2 x₀.2) := by
    intro ⟨⟨L, T⟩, L'⟩ hx
    obtain ⟨hprod, hPx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hLT, hL'm⟩ := Finset.mem_product.mp hprod
    obtain ⟨hLm, hTm⟩ := Finset.mem_product.mp hLT
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨hLsk L hLm, hTsk T hTm⟩, hLsk L' hL'm⟩, (hP L T L').mp hPx⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨⟨L₀, T₀⟩, L'₀⟩ hx₀ ↦ ?_
  obtain ⟨hprod₀, hPx₀⟩ := Finset.mem_filter.mp hx₀
  obtain ⟨hLT₀, hL'₀m⟩ := Finset.mem_product.mp hprod₀
  obtain ⟨hL₀m, hT₀m⟩ := Finset.mem_product.mp hLT₀
  let fibL := (validLeftRibbons n d D_V).filter (fun L ↦ L.midSkeleton = L₀)
  let fibT := (validMiddleRibbons n d D_V).filter (fun T ↦ T.midSkeleton = T₀)
  let fibL' := (validLeftRibbons n d D_V).filter (fun L' ↦ L'.midSkeleton = L'₀)
  have hfib_eq : (((validLeftRibbons n d D_V ×ˢ validMiddleRibbons n d D_V) ×ˢ
        validLeftRibbons n d D_V).filter fun x ↦ P x.1.1 x.1.2 x.2).filter
        (fun x ↦ skMap x = ((L₀, T₀), L'₀)) =
      (fibL ×ˢ fibT) ×ˢ fibL' := by
    ext ⟨⟨L, T⟩, L'⟩
    simp only [Finset.mem_filter, Finset.mem_product, skMap, Prod.mk.injEq, fibL, fibT, fibL']
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, ⟨h4, h5⟩, h6⟩
      exact ⟨⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩, ⟨h3, h6⟩⟩
    · rintro ⟨⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩, ⟨h3, h6⟩⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, (hP L T L').mpr (by rw [h4, h5, h6]; exact hPx₀)⟩, ⟨h4, h5⟩, h6⟩
  rw [hfib_eq]
  have hraw : ∑ x ∈ (fibL ×ˢ fibT) ×ˢ fibL',
        halfScaleMatInv n d p *
          ((ribbonCoeff k p x.1.1 * ribbonCoeff k p x.1.2 * ribbonCoeff k p x.2) •
            (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)) *
          halfScaleMatInv n d p =
      (∑ L ∈ fibL, halfScaleMatInv n d p * (ribbonCoeff k p L • L.subMatrix d p ω)) *
      (∑ T ∈ fibT, ribbonCoeff k p T • T.subMatrix d p ω) *
      (∑ L' ∈ fibL', (ribbonCoeff k p L' • (L'.subMatrix d p ω)ᵀ) *
        halfScaleMatInv n d p) := by
    rw [prod_three_sum_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1; ring
  rw [hraw]
  have hTfib := sum_middle_fiber_eq_aug (d := d) (D_V := D_V) (k := k) hp0 hp1 hT₀m ω
  have hpi_T := augChainMat_mul_pi (d := d) k p ω [] T₀ (Finset.mem_filter.mp hT₀m).2.2
    (fun _ h ↦ (List.not_mem_nil h).elim)
  have hmid_ins := insert_pi_halfScale hp1 ω
    (∑ T ∈ fibT, ribbonCoeff k p T • T.subMatrix d p ω)
    (augChainMat n d k p ω [] T₀)
    (by rw [Finset.mul_sum, Finset.sum_mul]; exact hTfib) hpi_T.1 hpi_T.2
  rw [hmid_ins, ← sum_left_fiber_eq_aug hp0 hp1 hL₀m ω,
    ← sum_left_fiber_transpose_eq_aug hp0 hp1 hL'₀m ω]
  simp only [fibL, fibL', Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]

/-- `S_half⁻¹ * decompTVert j * S_half⁻¹ = augTVert j`. -/
theorem halfScale_decompTVert_eq_aug {n d D_V C j : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ω : NonDiagEdge n → Bool) :
    halfScaleMatInv n d p * decompTVert n d D_V C j k p ω * halfScaleMatInv n d p =
      augTVert n d D_V C j k p ω := by
  classical
  unfold augTVert; simp only [decompTVert_eq]
  have hP : ∀ L (c : List (Ribbon n × Ribbon n) × Ribbon n) L',
      (L.B = (chainRibbon c.1 c.2).A ∧ (chainRibbon c.1 c.2).B = L'.B ∧
        (D_V < properVertsWith L (c.1.map Prod.fst) ∨
          D_V < properVertsWith L' (c.1.map Prod.snd))) ↔
      (L.midSkeleton.B = (chainRibbon (chainMidSkeleton c.1 c.2).1 (chainMidSkeleton c.1 c.2).2).A ∧
        (chainRibbon (chainMidSkeleton c.1 c.2).1 (chainMidSkeleton c.1 c.2).2).B =
          L'.midSkeleton.B ∧
        (D_V < properVertsWith L.midSkeleton ((chainMidSkeleton c.1 c.2).1.map Prod.fst) ∨
          D_V < properVertsWith L'.midSkeleton ((chainMidSkeleton c.1 c.2).1.map Prod.snd))) := by
    intro L ⟨pairs, T⟩ L'
    have hVAB := chainRibbon_midSkeleton_VAB pairs T
    have hmap1 : (pairs.map fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)).map Prod.fst =
        (pairs.map Prod.fst).map Ribbon.midSkeleton := by simp [List.map_map, Function.comp_def]
    have hmap2 : (pairs.map fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)).map Prod.snd =
        (pairs.map Prod.snd).map Ribbon.midSkeleton := by simp [List.map_map, Function.comp_def]
    simp only [chainMidSkeleton_eq, hVAB.2.1, hVAB.2.2, hmap1, hmap2,
      properVertsWith_map_midSkeleton]; rfl
  convert halfScale_triple_sum_eq_aug hp0 hp1 ω _ hP

/-- `S_half⁻¹ * decompTVertInit * S_half⁻¹ = augTVertInit`. -/
theorem halfScale_decompTVertInit_eq_aug {n d D_V : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ω : NonDiagEdge n → Bool) :
    halfScaleMatInv n d p * decompTVertInit n d D_V k p ω * halfScaleMatInv n d p =
      augTVertInit n d D_V k p ω := by
  classical
  unfold augTVertInit; simp only [decompTVertInit_eq]
  have hP : ∀ L T L' : Ribbon n,
      (IsProperlyComposableTriple L T L' ∧ D_V < (L.V ∪ T.V ∪ L'.V).card) ↔
      (IsProperlyComposableTriple L.midSkeleton T.midSkeleton L'.midSkeleton ∧
        D_V < (L.midSkeleton.V ∪ T.midSkeleton.V ∪ L'.midSkeleton.V).card) := fun _ _ _ ↦ Iff.rfl
  convert halfScale_init_triple_eq_aug hp0 hp1 ω _ hP

/-- `S_half⁻¹ * decompTEdgeInitAll * S_half⁻¹ = augTEdgeInitAll`. -/
theorem halfScale_decompTEdgeInitAll_eq_aug {n d D_V C : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ω : NonDiagEdge n → Bool) :
    halfScaleMatInv n d p * decompTEdgeInitAll n d D_V C k p ω * halfScaleMatInv n d p =
      augTEdgeInitAll n d D_V C k p ω := by
  classical
  unfold augTEdgeInitAll; simp only [decompTEdgeInitAll_eq]
  have hP : ∀ L T L' : Ribbon n,
      (IsProperlyComposableTriple L T L' ∧ T.V.card + C * d < T.midEdges.card) ↔
      (IsProperlyComposableTriple L.midSkeleton T.midSkeleton L'.midSkeleton ∧
        T.midSkeleton.V.card + C * d < T.midSkeleton.midEdges.card) := fun L T L' ↦ by
    simp only [isProperlyComposableTriple_eq, leftIntersectVerts_eq, rightIntersectVerts_eq,
      midSkeleton_midEdges]; rfl
  convert halfScale_init_triple_eq_aug hp0 hp1 ω _ hP

/-- `S_half⁻¹ * decompTEdgeStep j * S_half⁻¹ = augTEdgeStep j`. -/
theorem halfScale_decompTEdgeStep_eq_aug {n d D_V C j : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ω : NonDiagEdge n → Bool) :
    halfScaleMatInv n d p * decompTEdgeStep n d D_V C j k p ω * halfScaleMatInv n d p =
      augTEdgeStep n d D_V C j k p ω := by
  classical
  unfold augTEdgeStep; simp only [decompTEdgeStep_eq]
  rw [Finset.mul_sum, Finset.sum_mul]
  let skMap : ((Ribbon n × Ribbon n) × (Ribbon n × Ribbon n)) ×
        (List (Ribbon n × Ribbon n) × Ribbon n) →
      ((Ribbon n × Ribbon n) × (Ribbon n × Ribbon n)) ×
        (List (Ribbon n × Ribbon n) × Ribbon n) :=
    fun x ↦ (((x.1.1.1.midSkeleton, x.1.1.2.midSkeleton),
      (x.1.2.1.midSkeleton, x.1.2.2.midSkeleton)), chainMidSkeleton x.2.1 x.2.2)
  have hLsk : ∀ L ∈ validLeftRibbons n d D_V,
      L.midSkeleton ∈ validLeftMidSkeletons n d D_V := fun _ ↦
    midSkeleton_mem_validLeftMidSkeletons
  have hmid_eq : ∀ R : Ribbon n, R.midSkeleton.midEdges = R.midEdges := midSkeleton_midEdges
  have hP_iff : ∀ L L' G G' (c : List (Ribbon n × Ribbon n) × Ribbon n),
      G ∈ validLeftRibbons n d D_V → G' ∈ validLeftRibbons n d D_V →
      ((IsMiddleIntersectionRibbon G (chainRibbon c.1 c.2) G' ∧
        IsProperlyComposableTriple L (chainRibbon ((G, G') :: c.1) c.2) L' ∧
        properVertsWith L (G :: c.1.map Prod.fst) ≤ D_V ∧
        properVertsWith L' (G' :: c.1.map Prod.snd) ≤ D_V ∧
        (G.V.card + C * d < G.midEdges.card ∨ G'.V.card + C * d < G'.midEdges.card)) ↔
      (IsMiddleIntersectionRibbon G.midSkeleton
          (chainRibbon (chainMidSkeleton c.1 c.2).1 (chainMidSkeleton c.1 c.2).2) G'.midSkeleton ∧
        IsProperlyComposableTriple L.midSkeleton
          (chainRibbon ((G.midSkeleton, G'.midSkeleton) :: (chainMidSkeleton c.1 c.2).1)
            (chainMidSkeleton c.1 c.2).2) L'.midSkeleton ∧
        properVertsWith L.midSkeleton
          (G.midSkeleton :: (chainMidSkeleton c.1 c.2).1.map Prod.fst) ≤ D_V ∧
        properVertsWith L'.midSkeleton
          (G'.midSkeleton :: (chainMidSkeleton c.1 c.2).1.map Prod.snd) ≤ D_V ∧
        (G.midSkeleton.V.card + C * d < G.midSkeleton.midEdges.card ∨
          G'.midSkeleton.V.card + C * d < G'.midSkeleton.midEdges.card))) := by
    intro L L' G G' ⟨pairs, T⟩ hGm hG'm
    have hGL := (Finset.mem_filter.mp hGm).2
    have hG'L := (Finset.mem_filter.mp hG'm).2
    have hVAB := chainRibbon_midSkeleton_VAB pairs T
    have hVAB2 := chainRibbon_midSkeleton_VAB ((G, G') :: pairs) T
    have hmid_iff : IsMiddleIntersectionRibbon G (chainRibbon pairs T) G' ↔
        IsMiddleIntersectionRibbon G.midSkeleton
          (chainRibbon (pairs.map fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)) T.midSkeleton)
          G'.midSkeleton := by
      have h1 := Ribbon.isMiddleIntersection_iff_midSkeleton (Tk := chainRibbon pairs T)
        hGL.1 hGL.2.2.1 hG'L.1 hG'L.2.2.1
      simpa only [isMiddleIntersectionRibbon_iff, leftIntersectVerts_eq, rightIntersectVerts_eq,
        hVAB.1, hVAB.2.1, hVAB.2.2] using h1
    have hpc_iff : IsProperlyComposableTriple L (chainRibbon ((G, G') :: pairs) T) L' ↔
        IsProperlyComposableTriple L.midSkeleton
          (chainRibbon ((G.midSkeleton, G'.midSkeleton) ::
            pairs.map fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)) T.midSkeleton)
          L'.midSkeleton := by
      simp only [isProperlyComposableTriple_eq, leftIntersectVerts_eq, rightIntersectVerts_eq]
      simp only [List.map_cons] at hVAB2
      rw [hVAB2.1, hVAB2.2.1, hVAB2.2.2]; rfl
    have hV1_eq : properVertsWith L.midSkeleton
        (G.midSkeleton :: (pairs.map fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)).map Prod.fst) =
        properVertsWith L (G :: pairs.map Prod.fst) := by
      have hmap : G.midSkeleton :: (pairs.map fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)).map
          Prod.fst = (G :: pairs.map Prod.fst).map Ribbon.midSkeleton := by
        simp [List.map_map, Function.comp_def]
      rw [hmap, properVertsWith_map_midSkeleton]
    have hV2_eq : properVertsWith L'.midSkeleton
        (G'.midSkeleton :: (pairs.map fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)).map Prod.snd) =
        properVertsWith L' (G' :: pairs.map Prod.snd) := by
      have hmap : G'.midSkeleton :: (pairs.map fun q ↦ (q.1.midSkeleton, q.2.midSkeleton)).map
          Prod.snd = (G' :: pairs.map Prod.snd).map Ribbon.midSkeleton := by
        simp [List.map_map, Function.comp_def]
      rw [hmap, properVertsWith_map_midSkeleton]
    simp only [chainMidSkeleton_eq, hmid_iff, hpc_iff, hV1_eq, hV2_eq, hmid_eq]
    rfl
  have hmaps : ∀ x ∈ ((((validLeftRibbons n d D_V ×ˢ validLeftRibbons n d D_V) ×ˢ
        (validLeftRibbons n d D_V ×ˢ validLeftRibbons n d D_V)) ×ˢ
        validMidIntChains n d D_V C j).filter fun x ↦
          IsMiddleIntersectionRibbon x.1.2.1 (chainRibbon x.2.1 x.2.2) x.1.2.2 ∧
          IsProperlyComposableTriple x.1.1.1 (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2)
            x.1.1.2 ∧
          properVertsWith x.1.1.1 (x.1.2.1 :: x.2.1.map Prod.fst) ≤ D_V ∧
          properVertsWith x.1.1.2 (x.1.2.2 :: x.2.1.map Prod.snd) ≤ D_V ∧
          (x.1.2.1.V.card + C * d < x.1.2.1.midEdges.card ∨
            x.1.2.2.V.card + C * d < x.1.2.2.midEdges.card)),
      skMap x ∈ ((((validLeftMidSkeletons n d D_V ×ˢ validLeftMidSkeletons n d D_V) ×ˢ
        (validLeftMidSkeletons n d D_V ×ˢ validLeftMidSkeletons n d D_V)) ×ˢ
        validMidIntChainsSk n d D_V C j).filter fun x₀ ↦
          IsMiddleIntersectionRibbon x₀.1.2.1 (chainRibbon x₀.2.1 x₀.2.2) x₀.1.2.2 ∧
          IsProperlyComposableTriple x₀.1.1.1
            (chainRibbon ((x₀.1.2.1, x₀.1.2.2) :: x₀.2.1) x₀.2.2) x₀.1.1.2 ∧
          properVertsWith x₀.1.1.1 (x₀.1.2.1 :: x₀.2.1.map Prod.fst) ≤ D_V ∧
          properVertsWith x₀.1.1.2 (x₀.1.2.2 :: x₀.2.1.map Prod.snd) ≤ D_V ∧
          (x₀.1.2.1.V.card + C * d < x₀.1.2.1.midEdges.card ∨
            x₀.1.2.2.V.card + C * d < x₀.1.2.2.midEdges.card)) := by
    intro ⟨⟨⟨L, L'⟩, ⟨G, G'⟩⟩, c⟩ hx
    obtain ⟨hprod, hP⟩ := Finset.mem_filter.mp hx
    obtain ⟨hLG, hcm⟩ := Finset.mem_product.mp hprod
    obtain ⟨hLL', hGG'⟩ := Finset.mem_product.mp hLG
    obtain ⟨hLm, hL'm⟩ := Finset.mem_product.mp hLL'
    obtain ⟨hGm, hG'm⟩ := Finset.mem_product.mp hGG'
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hLsk L hLm, hLsk L' hL'm⟩,
       Finset.mem_product.mpr ⟨hLsk G hGm, hLsk G' hG'm⟩⟩,
      mem_validMidIntChainsSk.mpr (isValidMidIntChain_iff_sk.mp (mem_validMidIntChains.mp hcm)).1⟩,
      (hP_iff L L' G G' c hGm hG'm).mp hP⟩
  have hstep := (Finset.sum_fiberwise_of_maps_to hmaps fun x ↦ halfScaleMatInv n d p *
      ((ribbonCoeff k p x.1.1.1 * chainCoeff k p ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2 *
          ribbonCoeff k p x.1.1.2) •
        (x.1.1.1.subMatrix d p ω *
          (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2).subMatrix d p ω *
          (x.1.1.2.subMatrix d p ω)ᵀ)) *
      halfScaleMatInv n d p).symm
  refine (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl).trans (hstep.trans ?_)
  refine Finset.sum_congr (by ext; simp) fun ⟨⟨⟨L₀, L'₀⟩, ⟨G₀, G'₀⟩⟩, c₀⟩ hx₀ ↦ ?_
  obtain ⟨hprod₀, hP₀⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx₀
  obtain ⟨hLG₀, hc₀m⟩ := Finset.mem_product.mp hprod₀
  obtain ⟨hLL'₀, hGG'₀⟩ := Finset.mem_product.mp hLG₀
  obtain ⟨hL₀m, hL'₀m⟩ := Finset.mem_product.mp hLL'₀
  obtain ⟨hG₀m, hG'₀m⟩ := Finset.mem_product.mp hGG'₀
  let fibL := (validLeftRibbons n d D_V).filter (fun L ↦ L.midSkeleton = L₀)
  let fibL' := (validLeftRibbons n d D_V).filter (fun L' ↦ L'.midSkeleton = L'₀)
  let fibG := (validLeftRibbons n d D_V).filter (fun G ↦ G.midSkeleton = G₀)
  let fibG' := (validLeftRibbons n d D_V).filter (fun G' ↦ G'.midSkeleton = G'₀)
  let fibC := (validMidIntChains n d D_V C j).filter
    (fun c ↦ chainMidSkeleton c.1 c.2 = c₀)
  have hfib_eq : (((((validLeftRibbons n d D_V ×ˢ validLeftRibbons n d D_V) ×ˢ
        (validLeftRibbons n d D_V ×ˢ validLeftRibbons n d D_V)) ×ˢ
        validMidIntChains n d D_V C j).filter fun x ↦
          IsMiddleIntersectionRibbon x.1.2.1 (chainRibbon x.2.1 x.2.2) x.1.2.2 ∧
          IsProperlyComposableTriple x.1.1.1 (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2)
            x.1.1.2 ∧
          properVertsWith x.1.1.1 (x.1.2.1 :: x.2.1.map Prod.fst) ≤ D_V ∧
          properVertsWith x.1.1.2 (x.1.2.2 :: x.2.1.map Prod.snd) ≤ D_V ∧
          (x.1.2.1.V.card + C * d < x.1.2.1.midEdges.card ∨
            x.1.2.2.V.card + C * d < x.1.2.2.midEdges.card)).filter
        fun x ↦ skMap x = (((L₀, L'₀), (G₀, G'₀)), c₀)) =
      ((fibL ×ˢ fibL') ×ˢ (fibG ×ˢ fibG')) ×ˢ fibC := by
    ext ⟨⟨⟨L, L'⟩, ⟨G, G'⟩⟩, c⟩
    simp only [Finset.mem_filter, Finset.mem_product, skMap, Prod.mk.injEq,
      fibL, fibL', fibG, fibG', fibC]
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩, _⟩, ⟨⟨h6, h7⟩, ⟨h8, h9⟩⟩, h10⟩
      exact ⟨⟨⟨⟨h1, h6⟩, ⟨h2, h7⟩⟩, ⟨⟨h3, h8⟩, ⟨h4, h9⟩⟩⟩, ⟨h5, h10⟩⟩
    · rintro ⟨⟨⟨⟨h1, h6⟩, ⟨h2, h7⟩⟩, ⟨⟨h3, h8⟩, ⟨h4, h9⟩⟩⟩, ⟨h5, h10⟩⟩
      exact ⟨⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩, (hP_iff L L' G G' c h3 h4).mpr
        (by rw [h6, h7, h8, h9, h10]; exact hP₀)⟩, ⟨⟨h6, h7⟩, ⟨h8, h9⟩⟩, h10⟩
  rw [hfib_eq]
  -- Factor the 5-fold sum!
  set SL := ∑ L ∈ fibL, halfScaleMatInv n d p * (ribbonCoeff k p L • L.subMatrix d p ω)
  set SG := ∑ G ∈ fibG, ribbonCoeff k p G • G.subMatrix d p ω
  set SC := ∑ c ∈ fibC, chainCoeff k p c.1 c.2 • (chainRibbon c.1 c.2).subMatrix d p ω
  set SG' := ∑ G' ∈ fibG', ribbonCoeff k p G' • (G'.subMatrix d p ω)ᵀ
  set SL' := ∑ L' ∈ fibL', (ribbonCoeff k p L' • (L'.subMatrix d p ω)ᵀ) * halfScaleMatInv n d p
  have h5 : ∑ x ∈ ((fibL ×ˢ fibL') ×ˢ (fibG ×ˢ fibG')) ×ˢ fibC,
        halfScaleMatInv n d p *
          ((ribbonCoeff k p x.1.1.1 *
              chainCoeff k p ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2 *
              ribbonCoeff k p x.1.1.2) •
            (x.1.1.1.subMatrix d p ω *
              (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2).subMatrix d p ω *
              (x.1.1.2.subMatrix d p ω)ᵀ)) *
          halfScaleMatInv n d p = SL * SG * SC * SG' * SL' := by
    have hmid_each : ∀ G ∈ fibG, ∀ G' ∈ fibG', ∀ c ∈ fibC,
        (chainRibbon ((G, G') :: c.1) c.2).subMatrix d p ω =
          G.subMatrix d p ω * (chainRibbon c.1 c.2).subMatrix d p ω * (G'.subMatrix d p ω)ᵀ := by
      intro G hG G' hG' c hc
      have hGsk := (Finset.mem_filter.mp hG).2; have hG'sk := (Finset.mem_filter.mp hG').2
      have hcsk := (Finset.mem_filter.mp hc).2
      have hVAB := chainRibbon_midSkeleton_VAB c.1 c.2
      have hB1 : G.B = (chainRibbon c.1 c.2).A := by
        have h1 := hP₀.1.2.2.1; rw [← hGsk, ← hcsk, chainMidSkeleton_eq, hVAB.2.1] at h1; exact h1
      have hB2 : (chainRibbon c.1 c.2).B = G'.B := by
        have h2 := hP₀.1.2.2.2.1
        rw [← hG'sk, ← hcsk, chainMidSkeleton_eq, hVAB.2.2] at h2; exact h2
      have hGB : G.B.card ≤ d :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).1).2.2.1
      have hG'B : G'.B.card ≤ d :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG').1).1).2.2.1
      rw [Ribbon.subMatrix_mul_eq_comp p G (chainRibbon c.1 c.2) hB1 hGB ω,
        ← Ribbon.subMatrix_transpose,
        Ribbon.subMatrix_mul_eq_comp p (G.comp (chainRibbon c.1 c.2) hB1) G'.transpose hB2
          (hB2.symm ▸ hG'B) ω]; rfl
    have hRHS : SL * SG * SC * SG' * SL' =
        ∑ L ∈ fibL, ∑ G ∈ fibG, ∑ c ∈ fibC, ∑ G' ∈ fibG', ∑ L' ∈ fibL',
          (halfScaleMatInv n d p * (ribbonCoeff k p L • L.subMatrix d p ω)) *
          (ribbonCoeff k p G • G.subMatrix d p ω) *
          (chainCoeff k p c.1 c.2 • (chainRibbon c.1 c.2).subMatrix d p ω) *
          (ribbonCoeff k p G' • (G'.subMatrix d p ω)ᵀ) *
          ((ribbonCoeff k p L' • (L'.subMatrix d p ω)ᵀ) * halfScaleMatInv n d p) := by
      dsimp only [SL, SG, SC, SG', SL']
      rw [prod_three_sum_eq, prod_three_sum_eq]; simp_rw [Finset.sum_product]
    rw [hRHS]; simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun G hG ↦ ?_
    conv_lhs => arg 2; ext L'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun G' hG' ↦ Finset.sum_congr rfl fun L' _ ↦ ?_
    rw [hmid_each G hG G' hG' c hc]
    simp only [chainCoeff_cons, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1; ring
  rw [h5]
  have hch := sum_chain_fiber_eq_augChainMat (d := d) (D_V := D_V) (C := C) (k := k) hp0 hp1 ω hc₀m
  have hpcs := isValidMidIntChainSk_pieces (mem_validMidIntChainsSk.mp hc₀m)
  have hpi_c := augChainMat_mul_pi (d := d) k p ω c₀.1 c₀.2 hpcs.1 hpcs.2
  have hmid_ins := insert_pi_halfScale hp1 ω SC (augChainMat n d k p ω c₀.1 c₀.2)
    (by dsimp only [SC]; rw [Finset.mul_sum, Finset.sum_mul]
        exact (Finset.sum_congr (by ext; simp [fibC]) fun _ _ ↦ rfl).trans hch) hpi_c.1 hpi_c.2
  have hinner : halfScaleMatInv n d p * (SG * SC * SG') * halfScaleMatInv n d p =
      augChainMat n d k p ω ((G₀, G'₀) :: c₀.1) c₀.2 := by
    rw [hmid_ins]; dsimp only [SG, SG']
    simp only [augChainMat, fibG, fibG', ← sum_left_fiber_eq_aug hp0 hp1 hG₀m ω,
      ← sum_left_fiber_transpose_eq_aug hp0 hp1 hG'₀m ω, Finset.sum_mul, Finset.mul_sum,
      Matrix.mul_assoc]
  have hpi_inner : indepProjMatrix n d ω * augChainMat n d k p ω ((G₀, G'₀) :: c₀.1) c₀.2 =
        augChainMat n d k p ω ((G₀, G'₀) :: c₀.1) c₀.2 ∧
      augChainMat n d k p ω ((G₀, G'₀) :: c₀.1) c₀.2 * indepProjMatrix n d ω =
        augChainMat n d k p ω ((G₀, G'₀) :: c₀.1) c₀.2 := by
    obtain ⟨hGv, hGsk⟩ := Finset.mem_filter.mp hG₀m
    obtain ⟨hG'v, hG'sk⟩ := Finset.mem_filter.mp hG'₀m
    exact augChainMat_mul_pi k p ω ((G₀, G'₀) :: c₀.1) c₀.2 hpcs.1 fun q hq ↦
      (List.mem_cons.mp hq).elim (fun h ↦ h ▸ ⟨(Finset.mem_filter.mp hGv).2, hGsk,
        (Finset.mem_filter.mp hG'v).2, hG'sk⟩) (hpcs.2 q)
  have hinner_ins := insert_pi_halfScale hp1 ω (SG * SC * SG')
    (augChainMat n d k p ω ((G₀, G'₀) :: c₀.1) c₀.2) hinner hpi_inner.1 hpi_inner.2
  rw [show SL * SG * SC * SG' * SL' = SL * (SG * SC * SG') * SL' by simp only [Matrix.mul_assoc],
    hinner_ins, ← sum_left_fiber_eq_aug hp0 hp1 hL₀m ω,
    ← sum_left_fiber_transpose_eq_aug hp0 hp1 hL'₀m ω]
  simp only [SL, SL', fibL, fibL', Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]

/-- Helper: any sum of left-skeleton-bordered matrices is invariant under `π` on both sides. -/
private lemma sum_left_aug_mul_pi {α : Type*} {n d D_V : ℕ} {k p : ℝ} {ω : NonDiagEdge n → Bool}
    {S : Finset α} {L₁ L₂ : α → Ribbon n}
    {M : α → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ}
    (hS : ∀ x ∈ S, L₁ x ∈ validLeftMidSkeletons n d D_V ∧ L₂ x ∈ validLeftMidSkeletons n d D_V) :
    let T := ∑ x ∈ S, ((AugRibbon.mFactor p (L₁ x) * ribbonCoeff k p (L₁ x)) •
        (augLeftOfMid (L₁ x)).subMatrix d p ω) * M x *
      ((AugRibbon.mFactor p (L₂ x) * ribbonCoeff k p (L₂ x)) •
        (augLeftOfMid (L₂ x)).subMatrix d p ω)ᵀ
    indepProjMatrix n d ω * T = T ∧ T * indepProjMatrix n d ω = T := by
  classical
  have hL_pi_left : ∀ L₀ ∈ validLeftMidSkeletons n d D_V,
      indepProjMatrix n d ω * (augLeftOfMid L₀).subMatrix d p ω =
        (augLeftOfMid L₀).subMatrix d p ω := fun L₀ hL₀ ↦ by
    obtain ⟨hLv, hLsk⟩ := Finset.mem_filter.mp hL₀
    exact (AugRibbon.permissible_has_pi p (augLeftOfMid_isPermissible
      (Finset.mem_filter.mp hLv).2 hLsk) ω).1
  have hL_pi_right : ∀ L'₀ ∈ validLeftMidSkeletons n d D_V,
      ((augLeftOfMid L'₀).subMatrix d p ω)ᵀ * indepProjMatrix n d ω =
        ((augLeftOfMid L'₀).subMatrix d p ω)ᵀ := fun L'₀ hL'₀ ↦ by
    have h := congrArg Matrix.transpose (hL_pi_left L'₀ hL'₀)
    simpa only [Matrix.transpose_mul, indepProjMatrix_transpose] using h
  refine ⟨?_, ?_⟩
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_smul, hL_pi_left _ (hS x hx).1]
  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      hL_pi_right _ (hS x hx).2]

/-- **Permissible augmented ribbon decomposition (`psdness.tex:596-616`)**:
for `0 < k / n`, `0 < p < 1`,
`renormalizedMomentMatrix = Π^{1/2} * (L_aug * (∑ (-1)^j F_aug_j) * L_augᵀ + truncVert_aug +
truncEdge_aug) * Π^{1/2}`. -/
theorem augmented_ribbon_decomposition {n d D_V C : ℕ} {k p : ℝ} (hkn : 0 < k / n)
    (hp0 : 0 < p) (hp1 : p < 1) (ω : NonDiagEdge n → Bool) :
    renormalizedMomentMatrix n d D_V k p ω =
      rescaledIndepProjSqrt n d p ω *
        (augLeftSumMatrix n d D_V k p ω *
            (∑ j ∈ Finset.range (2 * d + 1),
              ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω) *
            (augLeftSumMatrix n d D_V k p ω)ᵀ +
          augTruncErrorVerts n d D_V C k p ω + augTruncErrorEdges n d D_V C k p ω) *
        rescaledIndepProjSqrt n d p ω := by
  set M_aug :=
    augLeftSumMatrix n d D_V k p ω *
        (∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω) *
        (augLeftSumMatrix n d D_V k p ω)ᵀ +
      augTruncErrorVerts n d D_V C k p ω + augTruncErrorEdges n d D_V C k p ω
  -- Step 1: `S_half⁻¹ * renormalizedMomentMatrix * S_half⁻¹ = M_aug`
  have hconj : halfScaleMatInv n d p * renormalizedMomentMatrix n d D_V k p ω *
      halfScaleMatInv n d p = M_aug := by
    rw [full_ribbon_decomposition (C := C) hkn ω]
    simp only [Matrix.mul_add, Matrix.add_mul]
    have hmain :
        halfScaleMatInv n d p *
            (leftSumMatrix n d D_V k p ω *
              (∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ j) • decompF n d D_V C j k p ω) *
              (leftSumMatrix n d D_V k p ω)ᵀ) *
            halfScaleMatInv n d p =
          augLeftSumMatrix n d D_V k p ω *
            (∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω) *
            (augLeftSumMatrix n d D_V k p ω)ᵀ := by
      set Fsum := ∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ j) • augDecompF n d D_V C j k p ω
      have hFconj : halfScaleMatInv n d p *
          (∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ j) • decompF n d D_V C j k p ω) *
          halfScaleMatInv n d p = Fsum := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, halfScale_decompF_eq_aug hp0 hp1 ω]
      have hFpi : indepProjMatrix n d ω * Fsum = Fsum ∧ Fsum * indepProjMatrix n d ω = Fsum := by
        constructor
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.mul_smul, (augDecompF_mul_pi n d D_V C j k p ω).1]
        · rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.smul_mul, (augDecompF_mul_pi n d D_V C j k p ω).2]
      have hF_ins := insert_pi_halfScale hp1 ω
        (∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ j) • decompF n d D_V C j k p ω)
        Fsum hFconj hFpi.1 hFpi.2
      have hLT : (augLeftSumMatrix n d D_V k p ω)ᵀ =
          halfScaleMat n d p * indepProjMatrix n d ω *
            (leftSumMatrix n d D_V k p ω)ᵀ * halfScaleMatInv n d p := by
        have h := congrArg Matrix.transpose
          (halfScale_leftSumMatrix_mul_pi (d := d) (D_V := D_V) (k := k) hp0 hp1 ω)
        simpa only [Matrix.transpose_mul, halfScaleMat_transpose, halfScaleMatInv_transpose,
          indepProjMatrix_transpose, Matrix.mul_assoc] using h.symm
      rw [hLT, ← halfScale_leftSumMatrix_mul_pi hp0 hp1 ω, hF_ins]
      simp only [Matrix.mul_assoc]
    have hV : halfScaleMatInv n d p * truncErrorVerts n d D_V C k p ω * halfScaleMatInv n d p =
        augTruncErrorVerts n d D_V C k p ω := by
      unfold augTruncErrorVerts; simp only [truncErrorVerts_eq]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
        halfScale_decompTVertInit_eq_aug hp0 hp1 ω, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, halfScale_decompTVert_eq_aug hp0 hp1 ω]
    have hE : halfScaleMatInv n d p * truncErrorEdges n d D_V C k p ω * halfScaleMatInv n d p =
        augTruncErrorEdges n d D_V C k p ω := by
      unfold augTruncErrorEdges; simp only [truncErrorEdges_eq]
      rw [Matrix.mul_add, Matrix.add_mul, halfScale_decompTEdgeInitAll_eq_aug hp0 hp1 ω,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, halfScale_decompTEdgeStep_eq_aug hp0 hp1 ω]
    rw [hmain, hV, hE]
  -- Step 2: `π * M_aug = M_aug` and `M_aug * π = M_aug`
  have hM_pi : indepProjMatrix n d ω * M_aug = M_aug ∧ M_aug * indepProjMatrix n d ω = M_aug := by
    have hLpi := augLeftSumMatrix_mul_pi n d D_V k p ω
    have hLTpi : (augLeftSumMatrix n d D_V k p ω)ᵀ * indepProjMatrix n d ω =
        (augLeftSumMatrix n d D_V k p ω)ᵀ := by
      have h := congrArg Matrix.transpose hLpi.1
      simpa only [Matrix.transpose_mul, indepProjMatrix_transpose] using h
    have hTVi : indepProjMatrix n d ω * augTVertInit n d D_V k p ω = augTVertInit n d D_V k p ω ∧
        augTVertInit n d D_V k p ω * indepProjMatrix n d ω = augTVertInit n d D_V k p ω := by
      unfold augTVertInit; refine sum_left_aug_mul_pi (D_V := D_V) fun x hx ↦ ?_
      have h1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
      exact ⟨(Finset.mem_product.mp (Finset.mem_product.mp h1).1).1, (Finset.mem_product.mp h1).2⟩
    have hTEi : indepProjMatrix n d ω * augTEdgeInitAll n d D_V C k p ω =
          augTEdgeInitAll n d D_V C k p ω ∧
        augTEdgeInitAll n d D_V C k p ω * indepProjMatrix n d ω =
          augTEdgeInitAll n d D_V C k p ω := by
      unfold augTEdgeInitAll; refine sum_left_aug_mul_pi (D_V := D_V) fun x hx ↦ ?_
      have h1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
      exact ⟨(Finset.mem_product.mp (Finset.mem_product.mp h1).1).1, (Finset.mem_product.mp h1).2⟩
    have hTVj : ∀ j, indepProjMatrix n d ω * augTVert n d D_V C j k p ω =
          augTVert n d D_V C j k p ω ∧
        augTVert n d D_V C j k p ω * indepProjMatrix n d ω = augTVert n d D_V C j k p ω := by
      intro j; unfold augTVert; refine sum_left_aug_mul_pi (D_V := D_V) fun x hx ↦ ?_
      have h1 := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
      exact ⟨(Finset.mem_product.mp (Finset.mem_product.mp h1).1).1, (Finset.mem_product.mp h1).2⟩
    have hTEj : ∀ j, indepProjMatrix n d ω * augTEdgeStep n d D_V C j k p ω =
          augTEdgeStep n d D_V C j k p ω ∧
        augTEdgeStep n d D_V C j k p ω * indepProjMatrix n d ω =
          augTEdgeStep n d D_V C j k p ω := by
      intro j; unfold augTEdgeStep; refine sum_left_aug_mul_pi (D_V := D_V) fun x hx ↦ ?_
      have h := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1).1).1
      exact ⟨h.1, h.2⟩
    constructor
    · simp only [M_aug, augTruncErrorVerts, augTruncErrorEdges, Matrix.mul_add, Matrix.mul_neg]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLpi.1, hTVi.1, hTEi.1]
      simp only [Finset.mul_sum, Matrix.mul_smul]
      congr 1
      · congr 1; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [(hTVj j).1]
      · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [(hTEj j).1]
    · simp only [M_aug, augTruncErrorVerts, augTruncErrorEdges, Matrix.add_mul, Matrix.neg_mul]
      rw [Matrix.mul_assoc _ (augLeftSumMatrix n d D_V k p ω)ᵀ, hLTpi, hTVi.2, hTEi.2]
      simp only [Finset.sum_mul, Matrix.smul_mul]
      congr 1
      · congr 1; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [(hTVj j).2]
      · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [(hTEj j).2]
  -- Step 3: Conjugate back by `S_half` and absorb `π` into `Π^{1/2}`!
  calc renormalizedMomentMatrix n d D_V k p ω
      = halfScaleMat n d p * (halfScaleMatInv n d p * renormalizedMomentMatrix n d D_V k p ω *
            halfScaleMatInv n d p) * halfScaleMat n d p := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, halfScaleMat_mul_inv hp1, Matrix.one_mul,
          Matrix.mul_assoc, halfScaleMatInv_mul hp1, Matrix.mul_one]
    _ = (halfScaleMat n d p * indepProjMatrix n d ω) * M_aug *
          (indepProjMatrix n d ω * halfScaleMat n d p) := by
        rw [hconj]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc M_aug, hM_pi.2, ← Matrix.mul_assoc (indepProjMatrix n d ω), hM_pi.1]
    _ = rescaledIndepProjSqrt n d p ω * M_aug * rescaledIndepProjSqrt n d p ω := by
        rw [(halfScaleMat_mul_indepProj hp1 ω).1, (halfScaleMat_mul_indepProj hp1 ω).2]

/-! ### Splitting `augDecompF 0` into `π` (trivial ribbons) and nontrivial middle ribbons -/

/-- A ribbon is trivial if `V = A = B` and `E = 0`. -/
@[expose]
def Ribbon.IsTrivial {n : ℕ} (R : Ribbon n) : Prop :=
  R.V = R.A ∧ R.V = R.B ∧ R.E = 0

/-- Characterization of `Ribbon.IsTrivial`. -/
theorem Ribbon.isTrivial_iff {n : ℕ} (R : Ribbon n) :
    R.IsTrivial ↔ R.V = R.A ∧ R.V = R.B ∧ R.E = 0 := Iff.rfl

/-- Trivial ribbon on a vertex set `S ⊆ Fin n`. -/
@[expose, simps]
def trivialRibbon {n : ℕ} (S : Finset (Fin n)) : Ribbon n where
  V := S
  E := 0
  A := S
  B := S
  hA := Finset.Subset.refl S
  hB := Finset.Subset.refl S
  hE := fun _ h ↦ (Multiset.notMem_zero _ h).elim

/-- Nontrivial middle-ribbon part of `augDecompF 0`. -/
@[expose] noncomputable def augDecompF0Nontrivial (n d D_V C : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := by
  classical
  exact ∑ T₀ ∈ (validMiddleMidSkeletons n d D_V).filter
      (fun T₀ ↦ T₀.midEdges.card ≤ T₀.V.card + C * d ∧ ¬ T₀.IsTrivial),
    augChainMat n d k p ω [] T₀

/-- Sum formula for `augDecompF0Nontrivial`. -/
theorem augDecompF0Nontrivial_eq_sum (n d D_V C : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augDecompF0Nontrivial n d D_V C k p ω =
      ∑ T₀ ∈ @Finset.filter _ (fun T₀ ↦ T₀.midEdges.card ≤ T₀.V.card + C * d ∧ ¬ T₀.IsTrivial)
          (Classical.decPred _) (validMiddleMidSkeletons n d D_V),
        augChainMat n d k p ω [] T₀ := by
  classical unfold augDecompF0Nontrivial; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- **Splitting `augDecompF 0` (`psdness.tex:603-610`)**:
when `d ≤ D_V`, the trivial middle ribbons (`V = A = B, E = 0`) sum identically to
`indepProjMatrix n d ω`, so `augDecompF 0 = π + augDecompF0Nontrivial`. -/
theorem augDecompF_zero_split {n d D_V C : ℕ} (hd : d ≤ D_V) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    augDecompF n d D_V C 0 k p ω =
      indepProjMatrix n d ω + augDecompF0Nontrivial n d D_V C k p ω := by
  classical
  unfold augDecompF augDecompF0Nontrivial validMidIntChainsSk
  set base := (validMiddleMidSkeletons n d D_V).filter
    fun T₀ ↦ T₀.midEdges.card ≤ T₀.V.card + C * d
  have hsum_img : ∑ c₀ ∈ base.image (fun T₀ ↦ (([] : List (Ribbon n × Ribbon n)), T₀)),
        augChainMat n d k p ω c₀.1 c₀.2 =
      ∑ T₀ ∈ base, augChainMat n d k p ω [] T₀ := by
    refine Finset.sum_image fun a _ b _ h ↦ (Prod.mk.inj h).2
  rw [hsum_img]
  let triv := base.filter fun T₀ ↦ T₀.IsTrivial
  let nontriv := base.filter fun T₀ ↦ ¬ T₀.IsTrivial
  have hsplit : ∑ T₀ ∈ base, augChainMat n d k p ω [] T₀ =
      (∑ T₀ ∈ triv, augChainMat n d k p ω [] T₀) +
      ∑ T₀ ∈ nontriv, augChainMat n d k p ω [] T₀ := by
    have hdisj : Disjoint triv nontriv :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext T₀; simp only [triv, nontriv, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ by by_cases ht : T₀.IsTrivial <;> [exact Or.inl ⟨h, ht⟩; exact Or.inr ⟨h, ht⟩],
      fun h ↦ h.elim And.left And.left⟩
  have hnontriv_eq : nontriv = (validMiddleMidSkeletons n d D_V).filter
      (fun T₀ ↦ T₀.midEdges.card ≤ T₀.V.card + C * d ∧ ¬ T₀.IsTrivial) := by
    ext T₀; simp only [nontriv, base, Finset.mem_filter]; tauto
  rw [hsplit, hnontriv_eq]
  congr 1
  -- Bijection between `triv` and `Finset.univ : Finset (SubsetsLe n d)` via `S ↦ trivialRibbon S.1`
  have htriv_mem : ∀ S : SubsetsLe n d, trivialRibbon S.1 ∈ triv := fun S ↦ by
    have hprop : (trivialRibbon S.1).IsProper := Ribbon.isProper_iff.mpr Multiset.nodup_zero
    have hsk : (trivialRibbon S.1).IsMidSkeleton :=
      ⟨hprop, by ext e; simp [trivialRibbon, Ribbon.midEdges_eq, Ribbon.edgeSupport_eq]⟩
    have hmid : (trivialRibbon S.1).IsMiddle := by
      have hmvs : IsMinVertexSep (trivialRibbon S.1).simpleGraph S.1 S.1 S.1 := by
        refine ⟨isVertexSep_left _ _ _, ?_⟩
        refine le_antisymm ?_ (mvsCard_le_left _ _ _)
        obtain ⟨U, hU⟩ := exists_mvs (trivialRibbon S.1).simpleGraph S.1 S.1
        rw [← hU.2]
        refine Finset.card_le_card fun x hx ↦ ?_
        have := hU.1 x hx x hx (SimpleGraph.Walk.nil)
        obtain ⟨z, hz, hzU⟩ := this
        have hzx : z = x := by simpa using hz
        exact hzx ▸ hzU
      exact ⟨⟨hmvs, fun _ _ ↦ isVertexSep_left _ _ _⟩, ⟨hmvs, fun _ _ ↦ isVertexSep_left _ _ _⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_properRibbonsLe.mpr ⟨hprop, S.2, S.2, S.2.trans hd⟩, hmid, hsk⟩, ?_⟩, rfl, rfl, rfl⟩
    simp [trivialRibbon, Ribbon.midEdges_eq, Ribbon.edgeSupport_eq]
  have htriv_val : ∀ S : SubsetsLe n d,
      augChainMat n d k p ω [] (trivialRibbon S.1) =
        Matrix.of fun I J ↦
          if I.1 = S.1 ∧ J.1 = S.1 then indSetIndicator (edgesInside S.1) ω else 0 := by
    intro S
    have hdc : (trivialRibbon S.1).disconnComps = ∅ := by
      simp [Ribbon.disconnComps_eq, Ribbon.disconnVerts_eq, trivialRibbon]
    have hpi_card : (Fintype.piFinset fun C : {C // C ∈ (trivialRibbon S.1).disconnComps} ↦
        crossEdges ((trivialRibbon S.1).A ∩ (trivialRibbon S.1).B) C.1).card = 1 := by
      rw [Fintype.card_piFinset]
      have hU : (Finset.univ : Finset {C // C ∈ (trivialRibbon S.1).disconnComps}) = ∅ := by
        ext ⟨C, hC⟩; rw [hdc] at hC; exact (Finset.notMem_empty _ hC).elim
      rw [hU, Finset.prod_empty]
    obtain ⟨f₀, hf₀⟩ := Finset.card_eq_one.mp hpi_card
    have hf₀_mem : f₀ ∈ Fintype.piFinset fun C : {C // C ∈ (trivialRibbon S.1).disconnComps} ↦
        crossEdges ((trivialRibbon S.1).A ∩ (trivialRibbon S.1).B) C.1 :=
      hf₀ ▸ Finset.mem_singleton_self _
    have hperm_eq : permMiddleOfMidSet (trivialRibbon S.1) =
        {augMiddleOfMid (trivialRibbon S.1) (fun C hC ↦ f₀ ⟨C, hC⟩)
          (fun C hC ↦ Fintype.mem_piFinset.mp hf₀_mem ⟨C, hC⟩)} := by
      simp only [permMiddleOfMidSet_eq]
      ext R
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_singleton]
      constructor
      · rintro ⟨f, hf, rfl⟩
        have hfeq : f = f₀ := Finset.mem_singleton.mp (hf₀ ▸ hf)
        subst hfeq; rfl
      · rintro rfl
        exact ⟨f₀, hf₀_mem, rfl⟩
    rw [augChainMat, hperm_eq, Finset.sum_singleton]
    set R₀ := augMiddleOfMid (trivialRibbon S.1) (fun C hC ↦ f₀ ⟨C, hC⟩)
      (fun C hC ↦ Fintype.mem_piFinset.mp hf₀_mem ⟨C, hC⟩)
    have hRV : R₀.V = S.1 := rfl
    have hRA : R₀.A = S.1 := rfl
    have hRB : R₀.B = S.1 := rfl
    have hdc_att : (trivialRibbon S.1).disconnComps.attach = ∅ := by
      ext ⟨C, hC⟩; rw [hdc] at hC; exact (Finset.notMem_empty _ hC).elim
    have hE0 : R₀.E = 0 := by
      have h1 : (trivialRibbon S.1).midEdges = ∅ := by
        ext e; simp [trivialRibbon, Ribbon.midEdges_eq, Ribbon.edgeSupport_eq]
      change ((trivialRibbon S.1).midEdges ∪ _).val = 0
      rw [h1, hdc_att]; simp
    have hQ0 : R₀.Q_quasi = 0 := by
      change ((trivialRibbon S.1).disconnComps.attach.val.map _) = 0; rw [hdc_att]; rfl
    have hF0 : R₀.F_miss = edgesInside S.1 := by
      change (trivialRibbon S.1).bdEdges ∪
        crossEdges ((trivialRibbon S.1).A ∩ (trivialRibbon S.1).B)
          (trivialRibbon S.1).connFromOuter = _
      have hc0 : (trivialRibbon S.1).connFromOuter = ∅ := by
        ext v; simp [Ribbon.connFromOuter_eq, trivialRibbon]
      have hx0 : crossEdges ((trivialRibbon S.1).A ∩ (trivialRibbon S.1).B) ∅ = ∅ := by
        ext e; simp [crossEdges_eq]
      rw [hc0, hx0, Finset.union_empty]; simp [Ribbon.bdEdges_eq, trivialRibbon]
    have hm1 : AugRibbon.mFactor p R₀.toRibbon = 1 := by
      simp only [AugRibbon.mFactor_eq, AugRibbon.toRibbon_V, AugRibbon.toRibbon_A,
        AugRibbon.toRibbon_B, hRV, hRA, hRB, Finset.inter_self, Finset.union_self,
        Finset.sdiff_self, Finset.card_empty, zero_mul, Nat.cast_zero, add_zero]
      rw [show (S.1.card.choose 2 : ℝ) / 2 + (S.1.card.choose 2 : ℝ) / 2 -
        (S.1.card.choose 2 : ℝ) = 0 by ring, Real.rpow_zero]
    have hc1 : ribbonCoeff k p R₀.toRibbon = 1 := by
      simp only [ribbonCoeff_eq, AugRibbon.toRibbon_V, AugRibbon.toRibbon_E, AugRibbon.toRibbon_A,
        AugRibbon.toRibbon_B, hRV, hRA, hRB, hE0, Multiset.card_zero, pow_zero, mul_one]
      rw [show (S.1.card : ℝ) - ((S.1.card + S.1.card : ℕ) : ℝ) / 2 = 0 by push_cast; ring,
        Real.rpow_zero]
    rw [hm1, hc1, mul_one, one_smul]
    ext I J
    simp only [AugRibbon.subMatrix_apply, Matrix.of_apply, hRA, hRB, hE0, hQ0, hF0,
      pBiasedCharMultiset_zero, Multiset.map_zero, Multiset.prod_zero, one_mul, mul_one]
  have hsum_triv : ∑ T₀ ∈ triv, augChainMat n d k p ω [] T₀ =
      ∑ S : SubsetsLe n d, Matrix.of fun I J ↦
        if I.1 = S.1 ∧ J.1 = S.1 then indSetIndicator (edgesInside S.1) ω else 0 := by
    symm
    refine Finset.sum_bij (fun S _ ↦ trivialRibbon S.1) (fun S _ ↦ htriv_mem S)
      (fun S₁ _ S₂ _ hEq ↦ Subtype.ext (congrArg Ribbon.V hEq)) ?_ (fun S _ ↦ (htriv_val S).symm)
    intro T₀ hT₀
    obtain ⟨hT₀b, hVA, hVB, hE0⟩ := Finset.mem_filter.mp hT₀
    have hAd := (mem_properRibbonsLe.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hT₀b).1).1).2.1
    exact ⟨⟨T₀.V, hVA ▸ hAd⟩, Finset.mem_univ _, Ribbon.ext rfl hE0.symm hVA hVB⟩
  rw [hsum_triv]; ext I J
  simp only [Matrix.sum_apply, Matrix.of_apply, indepProjMatrix_eq_diagonal, Matrix.diagonal]
  by_cases hIJ : I = J
  · subst hIJ; rw [ite_eq_left rfl, Finset.sum_eq_single I]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro S _ hne; rw [ite_eq_right fun h ↦ hne (Subtype.ext h.1.symm)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hIJ]
    exact Finset.sum_eq_zero fun S _ ↦ ite_eq_right fun h ↦ hIJ (Subtype.ext (h.1.trans h.2.symm))

end Papers.arxiv_2111_09250
