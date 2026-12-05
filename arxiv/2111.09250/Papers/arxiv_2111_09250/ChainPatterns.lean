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

public import Papers.arxiv_2111_09250.DecompMultiplicity
public import Papers.arxiv_2111_09250.IntersectionTradeoff

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chain Items, Factor Tuples, and Induced Intersection Patterns (`psdness.tex` §6.8)

Algebraic and combinatorial bridge from sparse conditioned middle-intersection chains in
`sparseAugDecompF` to composable `(2j + 1)`-tuples of augmented ribbons and their induced
`AugIntersectionPattern`s:

- `ChainItem`, `ChainItem.mapPerm`, `isValidMidIntChainSk_mapPerm`, `validChainItems`,
  `mem_validChainItems`, `mem_validChainItems_mapPerm`, `sparseAugDecompF_eq_sum_validChainItems`.
- `chainFactorList`, `chainFactor`, `chainFactor_mapPerm`, `chainFactor_injective_on_valid`,
  `chainFactorList_roles`, `chainFactorList_composable`, `augChainOfSk_fields_eq_chainFactor`,
  `stdWeight_transpose`, `chainCondWeight_abs_le`.
- `patternOfEmbeds`, `patternOfEmbedsMap`, `patternOfEmbedsMap_comp`,
  `patternOfEmbeds_embed_eq_augChainOfSk`, `chain_perm_conj_of_patternEquiv`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Chain Items, Permutation Action, and `validChainItems` -/

/-- A concrete sparse chain term `((ps, T₀), U)` appearing in `sparseAugDecompF`. -/
abbrev ChainItem (n : ℕ) := (List (Ribbon n × Ribbon n) × Ribbon n) × AugRibbon n

/-- Diagonal `Equiv.Perm (Fin n)` action on chain items. -/
@[expose]
def ChainItem.mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ChainItem n) : ChainItem n :=
  ((x.1.1.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ), x.1.2.mapPerm σ), x.2.mapPerm σ)

/-- Coordinate formula for `ChainItem.mapPerm`. -/
theorem ChainItem.mapPerm_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ChainItem n) :
    x.mapPerm σ =
      ((x.1.1.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ), x.1.2.mapPerm σ), x.2.mapPerm σ) := rfl

/-- `ChainItem.mapPerm 1 = id`. -/
theorem ChainItem.mapPerm_one {n : ℕ} (x : ChainItem n) : x.mapPerm 1 = x := by
  rcases x with ⟨⟨ps, T₀⟩, U⟩
  have h1 : (1 : Equiv.Perm (Fin n)).toEmbedding = Function.Embedding.refl _ := by ext a; rfl
  have hR1 : ∀ R : Ribbon n, R.mapPerm 1 = R := fun R ↦ by
    apply Ribbon.ext <;> simp [h1, permEdgeEmb_one]
  refine Prod.ext (Prod.ext ?_ (hR1 T₀)) (AugRibbon.mapPerm_one U)
  change (ps.map fun q ↦ (q.1.mapPerm 1, q.2.mapPerm 1)) = ps
  induction ps with
  | nil => rfl
  | cons q rest ih => simp only [List.map_cons, hR1 q.1, hR1 q.2, ih]

/-- `ChainItem.mapPerm` respects permutation multiplication. -/
theorem ChainItem.mapPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : ChainItem n) :
    x.mapPerm (σ * τ) = (x.mapPerm τ).mapPerm σ := by
  rcases x with ⟨⟨ps, T₀⟩, U⟩
  have hRm : ∀ R : Ribbon n, R.mapPerm (σ * τ) = (R.mapPerm τ).mapPerm σ := fun R ↦ by
    have h1 : (σ * τ).toEmbedding = τ.toEmbedding.trans σ.toEmbedding := by ext a; rfl
    apply Ribbon.ext
    · simp [h1, Finset.map_map]
    · simp only [Ribbon.mapPerm_E,
      Multiset.map_map]
      exact Multiset.map_congr rfl fun e _ ↦ permEdgeEmb_mul σ τ e
    · simp [h1, Finset.map_map]
    · simp [h1, Finset.map_map]
  refine Prod.ext (Prod.ext ?_ (hRm T₀)) (AugRibbon.mapPerm_mul σ τ U)
  change (ps.map fun q ↦ (q.1.mapPerm (σ * τ), q.2.mapPerm (σ * τ))) =
    (ps.map fun q ↦ (q.1.mapPerm τ, q.2.mapPerm τ)).map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)
  induction ps with
  | nil => rfl
  | cons q rest ih => simp only [List.map_cons, hRm q.1, hRm q.2, ih]

/-- `ChainItem.mapPerm σ` is injective. -/
theorem ChainItem.mapPerm_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (ChainItem.mapPerm σ) := fun x₁ x₂ h ↦ by
  have h' := congrArg (ChainItem.mapPerm σ⁻¹) h
  simpa [← ChainItem.mapPerm_mul, ChainItem.mapPerm_one] using h'

/-- Helper: `leftIntersectVerts` and `rightIntersectVerts` commute with `mapPerm`. -/
private lemma intersectVerts_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (G T G' : Ribbon n) :
    leftIntersectVerts (G.mapPerm σ) (T.mapPerm σ) (G'.mapPerm σ) =
      (leftIntersectVerts G T G').map σ.toEmbedding ∧
    rightIntersectVerts (G.mapPerm σ) (T.mapPerm σ) (G'.mapPerm σ) =
      (rightIntersectVerts G T G').map σ.toEmbedding := by
  have haux : ∀ X Y Z W : Finset (Fin n),
      ((X.map σ.toEmbedding \ Y.map σ.toEmbedding) ∩ (Z.map σ.toEmbedding ∪ W.map σ.toEmbedding)) =
        ((X \ Y) ∩ (Z ∪ W)).map σ.toEmbedding := fun X Y Z W ↦ by
    rw [← Finset.map_sdiff, ← Finset.map_union, ← Finset.map_inter]
  exact ⟨haux G.V G.B T.V G'.V, haux G'.V G'.B G.V T.V⟩

/-- Helper: `IsMiddleIntersectionRibbon` is `Equiv.Perm (Fin n)`-invariant. -/
private lemma isMiddleIntersectionRibbon_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (G T G' : Ribbon n) :
    IsMiddleIntersectionRibbon (G.mapPerm σ) (T.mapPerm σ) (G'.mapPerm σ) ↔
      IsMiddleIntersectionRibbon G T G' := by
  have hmap_eq : ∀ s t : Finset (Fin n), s.map σ.toEmbedding = t.map σ.toEmbedding ↔ s = t :=
    fun s t ↦ ⟨fun h ↦ Finset.map_injective σ.toEmbedding h, fun h ↦ h ▸ rfl⟩
  have hI := intersectVerts_mapPerm σ G T G'
  have hL_mvs : IsMinVertexSep (G.mapPerm σ).simpleGraph (G.mapPerm σ).A
      ((G.mapPerm σ).B ∪ leftIntersectVerts (G.mapPerm σ) (T.mapPerm σ) (G'.mapPerm σ))
      (G.mapPerm σ).A ↔
      IsMinVertexSep G.simpleGraph G.A (G.B ∪ leftIntersectVerts G T G') G.A := by
    rw [hI.1]
    change IsMinVertexSep (G.mapPerm σ).simpleGraph (G.A.map σ.toEmbedding)
      (G.B.map σ.toEmbedding ∪ (leftIntersectVerts G T G').map σ.toEmbedding)
      (G.A.map σ.toEmbedding) ↔ _
    rw [← Finset.map_union, Ribbon.mapPerm_isMinVertexSep]
  have hR_mvs : IsMinVertexSep (G'.mapPerm σ).simpleGraph (G'.mapPerm σ).A
      ((G'.mapPerm σ).B ∪ rightIntersectVerts (G.mapPerm σ) (T.mapPerm σ) (G'.mapPerm σ))
      (G'.mapPerm σ).A ↔
      IsMinVertexSep G'.simpleGraph G'.A (G'.B ∪ rightIntersectVerts G T G') G'.A := by
    rw [hI.2]
    change IsMinVertexSep (G'.mapPerm σ).simpleGraph (G'.A.map σ.toEmbedding)
      (G'.B.map σ.toEmbedding ∪ (rightIntersectVerts G T G').map σ.toEmbedding)
      (G'.A.map σ.toEmbedding) ↔ _
    rw [← Finset.map_union, Ribbon.mapPerm_isMinVertexSep]
  have h1 : (G.mapPerm σ).B = (T.mapPerm σ).A ↔ G.B = T.A := hmap_eq G.B T.A
  have h2 : (T.mapPerm σ).B = (G'.mapPerm σ).B ↔ T.B = G'.B := hmap_eq T.B G'.B
  have hne : (leftIntersectVerts (G.mapPerm σ) (T.mapPerm σ) (G'.mapPerm σ)).Nonempty ∨
      (rightIntersectVerts (G.mapPerm σ) (T.mapPerm σ) (G'.mapPerm σ)).Nonempty ↔
      (leftIntersectVerts G T G').Nonempty ∨ (rightIntersectVerts G T G').Nonempty := by
    rw [hI.1, hI.2, Finset.map_nonempty, Finset.map_nonempty]
  simp only [isMiddleIntersectionRibbon_iff]
  rw [Ribbon.mapPerm_isLeft, Ribbon.mapPerm_isLeft, h1, h2, hL_mvs, hR_mvs, hne]

/-- Helper: `properVertsList` is `Equiv.Perm (Fin n)`-invariant. -/
private lemma properVertsList_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Ribbon n)) :
    properVertsList (L.map (Ribbon.mapPerm σ)) = properVertsList L := by
  have hwith : ∀ (L' : List (Ribbon n)) (R : Ribbon n),
      properVertsWith (R.mapPerm σ) (L'.map (Ribbon.mapPerm σ)) = properVertsWith R L' := by
    intro L'; induction L' with
    | nil => intro R; simp
    | cons R₂ rs ih =>
      intro R
      simp only [List.map_cons, properVertsWith_cons, ih R₂]
      simp
  cases L with
  | nil => rfl
  | cons R rest => simp only [List.map_cons, properVertsList_cons, hwith]

/-- `IsValidMidIntChainSk` is `Equiv.Perm (Fin n)`-invariant. -/
theorem isValidMidIntChainSk_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ {j : ℕ} (ps : List (Ribbon n × Ribbon n)) (T₀ : Ribbon n),
      IsValidMidIntChainSk n d D_V C j
        (ps.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (T₀.mapPerm σ) ↔
      IsValidMidIntChainSk n d D_V C j ps T₀
  | 0, ps, T₀ => by
      classical
      have h1 : T₀.mapPerm σ ∈ validMiddleMidSkeletons n d D_V ↔
          T₀ ∈ validMiddleMidSkeletons n d D_V := by
        simp only [mem_validMiddleMidSkeletons, mem_properRibbonsLe,
          Ribbon.mapPerm_isProper, Ribbon.mapPerm_isMiddle, Ribbon.mapPerm_isMidSkeleton]
        simp
      have h2 : (T₀.mapPerm σ).midEdges.card ≤ (T₀.mapPerm σ).V.card + C * d ↔
          T₀.midEdges.card ≤ T₀.V.card + C * d := by
        rw [Ribbon.mapPerm_midEdges, Finset.card_map]; simp
      simp only [isValidMidIntChainSk_zero, List.map_eq_nil_iff, h1, h2]
  | j + 1, ps, T₀ => by
      classical
      have hL_inv : ∀ G : Ribbon n,
          G.mapPerm σ ∈ validLeftMidSkeletons n d D_V ↔ G ∈ validLeftMidSkeletons n d D_V := by
        intro G
        simp only [mem_validLeftMidSkeletons, mem_validLeftRibbons,
          mem_properRibbonsLe,
          Ribbon.mapPerm_isProper, Ribbon.mapPerm_isLeft, Ribbon.mapPerm_isMidSkeleton]
        simp
      have hcap_inv : ∀ G : Ribbon n,
          (G.mapPerm σ).midEdges.card ≤ (G.mapPerm σ).V.card + C * d ↔
            G.midEdges.card ≤ G.V.card + C * d := by
        intro G; rw [Ribbon.mapPerm_midEdges, Finset.card_map]; simp
      cases ps with
      | nil => simp [isValidMidIntChainSk_succ]
      | cons q rest =>
        simp only [List.map_cons, isValidMidIntChainSk_succ]
        constructor
        · rintro ⟨G₁, G₁', r₁, hEq, hrest, hG₁, hG₁', hmid, hV1, hV2, hc1, hc2⟩
          injection hEq with hq hr
          have hq1 : G₁ = q.1.mapPerm σ := (Prod.ext_iff.mp hq).1.symm
          have hq2 : G₁' = q.2.mapPerm σ := (Prod.ext_iff.mp hq).2.symm
          subst hq1; subst hq2; subst hr
          refine ⟨q.1, q.2, rest, rfl, (isValidMidIntChainSk_mapPerm σ rest T₀).mp hrest,
            (hL_inv q.1).mp hG₁, (hL_inv q.2).mp hG₁', ?_, ?_, ?_,
            (hcap_inv q.1).mp hc1, (hcap_inv q.2).mp hc2⟩
          · rw [chainRibbon_mapPerm] at hmid
            exact (isMiddleIntersectionRibbon_mapPerm σ _ _ _).mp hmid
          · have : (q.1.mapPerm σ ::
                (rest.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)).map Prod.fst) =
                (q.1 :: rest.map Prod.fst).map (Ribbon.mapPerm σ) := by
              simp [List.map_map, Function.comp_def]
            rwa [this, properVertsList_mapPerm] at hV1
          · have : (q.2.mapPerm σ ::
                (rest.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)).map Prod.snd) =
                (q.2 :: rest.map Prod.snd).map (Ribbon.mapPerm σ) := by
              simp [List.map_map, Function.comp_def]
            rwa [this, properVertsList_mapPerm] at hV2
        · rintro ⟨G₁, G₁', r₁, hEq, hrest, hG₁, hG₁', hmid, hV1, hV2, hc1, hc2⟩
          injection hEq with hq hr
          have hq1 : G₁ = q.1 := (Prod.ext_iff.mp hq).1.symm
          have hq2 : G₁' = q.2 := (Prod.ext_iff.mp hq).2.symm
          subst hq1; subst hq2; subst hr
          refine ⟨q.1.mapPerm σ, q.2.mapPerm σ, rest.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ),
            rfl, (isValidMidIntChainSk_mapPerm σ rest T₀).mpr hrest,
            (hL_inv q.1).mpr hG₁, (hL_inv q.2).mpr hG₁', ?_, ?_, ?_,
            (hcap_inv q.1).mpr hc1, (hcap_inv q.2).mpr hc2⟩
          · rw [chainRibbon_mapPerm]
            exact (isMiddleIntersectionRibbon_mapPerm σ _ _ _).mpr hmid
          · have : (q.1.mapPerm σ ::
                (rest.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)).map Prod.fst) =
                (q.1 :: rest.map Prod.fst).map (Ribbon.mapPerm σ) := by
              simp [List.map_map, Function.comp_def]
            rw [this, properVertsList_mapPerm]; exact hV1
          · have : (q.2.mapPerm σ ::
                (rest.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)).map Prod.snd) =
                (q.2 :: rest.map Prod.snd).map (Ribbon.mapPerm σ) := by
              simp [List.map_map, Function.comp_def]
            rw [this, properVertsList_mapPerm]; exact hV2

/-- All valid `10`-sparse chain items `((ps, T₀), U)` at depth `j`. -/
@[expose]
noncomputable def validChainItems (n d D_V C j : ℕ) : Finset (ChainItem n) := by
  classical
  exact (sparseValidMidIntChainsSk n d D_V C j).biUnion fun c₀ ↦
    ((permMiddleOfMidSet c₀.2).filter (AugRibbon.IsSparse 10)).map
      ⟨fun U ↦ (c₀, U), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

/-- BiUnion formula for `validChainItems`. -/
theorem validChainItems_eq (n d D_V C j : ℕ) :
    validChainItems n d D_V C j =
      @Finset.biUnion _ _ (Classical.decEq _) (sparseValidMidIntChainsSk n d D_V C j) fun c₀ ↦
        (@Finset.filter _ (AugRibbon.IsSparse 10) (Classical.decPred _)
            (permMiddleOfMidSet c₀.2)).map
          ⟨fun U ↦ (c₀, U), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
  classical
  unfold validChainItems
  ext x
  simp

/-- Membership characterization for `validChainItems`. -/
theorem mem_validChainItems {n d D_V C j : ℕ} {x : ChainItem n} :
    x ∈ validChainItems n d D_V C j ↔
      IsValidMidIntChainSk n d D_V C j x.1.1 x.1.2 ∧
      (∀ q ∈ x.1.1, (augLeftOfMid q.1).IsSparse 10 ∧ (augLeftOfMid q.2).IsSparse 10) ∧
      x.2 ∈ permMiddleOfMidSet x.1.2 ∧ x.2.IsSparse 10 := by
  classical
  rcases x with ⟨c₀, U⟩
  unfold validChainItems; simp only [sparseValidMidIntChainsSk_eq]
  simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter, mem_validMidIntChainsSk]
  constructor
  · rintro ⟨c₁, ⟨hval, hsp⟩, U₁, ⟨hU₁, hU₁sp⟩, hEq⟩
    cases hEq
    exact ⟨hval, hsp, hU₁, hU₁sp⟩
  · rintro ⟨hval, hsp, hU, hUsp⟩
    exact ⟨c₀, ⟨hval, hsp⟩, U, ⟨hU, hUsp⟩, rfl⟩

/-- `validChainItems` is `Equiv.Perm (Fin n)`-invariant. -/
theorem mem_validChainItems_mapPerm {n d D_V C j : ℕ} (σ : Equiv.Perm (Fin n)) (x : ChainItem n) :
    x.mapPerm σ ∈ validChainItems n d D_V C j ↔ x ∈ validChainItems n d D_V C j := by
  have hsp_inv : ∀ R : AugRibbon n, (R.mapPerm σ).IsSparse 10 ↔ R.IsSparse 10 := fun R ↦ by
    simp only [AugRibbon.isSparse_iff, AugRibbon.mapPerm_nonABEdges, AugRibbon.mapPerm_nonABVerts,
      Finset.card_map]
  simp only [mem_validChainItems, ChainItem.mapPerm, isValidMidIntChainSk_mapPerm,
    mem_permMiddleOfMidSet_mapPerm, hsp_inv]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h q hq
    have := h (q.1.mapPerm σ, q.2.mapPerm σ) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    simpa only [augLeftOfMid_mapPerm σ, hsp_inv] using this
  · intro h q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    simpa only [augLeftOfMid_mapPerm σ, hsp_inv] using h q₀ hq₀

/-- Exact expansion of `sparseAugDecompF` as a single sum over `validChainItems`. -/
theorem sparseAugDecompF_eq_sum_validChainItems (n d D_V C j : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    sparseAugDecompF n d D_V C j k p ω =
      ∑ x ∈ validChainItems n d D_V C j,
        chainCondWeight n d D_V C k p x.1.1 x.1.2 x.2 •
          (augChainOfSk x.1.1 x.2).subMatrix d p ω := by
  classical
  unfold validChainItems; simp only [sparseAugDecompF_eq_sum]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun c₀ hc₀ ↦ ?_
    have hval := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hc₀).1
    rw [sparseAugChainMat_eq_sum_augChain k p ω hval, Finset.sum_map]
    rfl
  · intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp h2
    exact hne (congrArg Prod.fst hEq).symm

/-! ### Ordered Factor List `(G_j, …, G_1, U, G'_1ᵀ, …, G'_jᵀ)` and Weight Bound -/

/-- The `(2 * ps.length + 1)`-element list `[G_j, …, G_1, U, G'_1ᵀ, …, G'_jᵀ]` of augmented
ribbon factors of a chain `(ps, U)`. -/
@[expose]
def chainFactorList {n : ℕ} : List (Ribbon n × Ribbon n) → AugRibbon n → List (AugRibbon n)
  | [], U => [U]
  | (G₀, G'₀) :: rest, U =>
      augLeftOfMid G₀ :: chainFactorList rest U ++ [(augLeftOfMid G'₀).transpose]

/-- Empty-list equation for `chainFactorList`. -/
@[simp] theorem chainFactorList_nil {n : ℕ} (U : AugRibbon n) :
    chainFactorList [] U = [U] := rfl

/-- Cons equation for `chainFactorList`. -/
@[simp] theorem chainFactorList_cons {n : ℕ} (G₀ G'₀ : Ribbon n)
    (rest : List (Ribbon n × Ribbon n)) (U : AugRibbon n) :
    chainFactorList ((G₀, G'₀) :: rest) U =
      augLeftOfMid G₀ :: chainFactorList rest U ++ [(augLeftOfMid G'₀).transpose] := rfl

/-- `(chainFactorList ps U).length = 2 * ps.length + 1`. -/
theorem chainFactorList_length {n : ℕ} (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n) :
    (chainFactorList ps U).length = 2 * ps.length + 1 := by
  induction ps with
  | nil => rfl
  | cons q rest ih => simp [chainFactorList, ih]; omega

/-- `chainFactorList` commutes with `mapPerm`. -/
theorem chainFactorList_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (ps : List (Ribbon n × Ribbon n))
    (U : AugRibbon n) :
    chainFactorList (ps.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (U.mapPerm σ) =
      (chainFactorList ps U).map (AugRibbon.mapPerm σ) := by
  induction ps with
  | nil => rfl
  | cons q rest ih =>
    simp [chainFactorList, ih, augLeftOfMid_mapPerm σ, AugRibbon.transpose_mapPerm]

/-- Helper: `(augLeftOfMid G).toRibbon = G`. -/
private lemma augLeftOfMid_toRibbon {n : ℕ} (G : Ribbon n) :
    (augLeftOfMid G).toRibbon = G := by
  cases G; rfl

/-- `chainFactorList` uniquely determines `(ps, U)`. -/
theorem chainFactorList_injective {n : ℕ} :
    ∀ {ps₁ ps₂ : List (Ribbon n × Ribbon n)} {U₁ U₂ : AugRibbon n},
      chainFactorList ps₁ U₁ = chainFactorList ps₂ U₂ → ps₁ = ps₂ ∧ U₁ = U₂
  | [], [], U₁, U₂, h => by
      simp only [chainFactorList, List.cons.injEq, and_true] at h
      exact ⟨rfl, h⟩
  | [], (G, G') :: rest, U₁, U₂, h => by
      have hlen := congrArg List.length h
      simp [chainFactorList_length] at hlen
  | (G, G') :: rest, [], U₁, U₂, h => by
      have hlen := congrArg List.length h
      simp [chainFactorList_length] at hlen
  | (G₁, G₁') :: r₁, (G₂, G₂') :: r₂, U₁, U₂, h => by
      simp only [chainFactorList, List.cons_append] at h
      injection h with hhd htl
      have hmid : chainFactorList r₁ U₁ = chainFactorList r₂ U₂ :=
        List.append_inj_left' htl (by simp)
      have hlast : [(augLeftOfMid G₁').transpose] = [(augLeftOfMid G₂').transpose] :=
        List.append_inj_right' htl (by simp)
      have hlast' : (augLeftOfMid G₁').transpose = (augLeftOfMid G₂').transpose := by
        simpa using hlast
      have hG₁ : G₁ = G₂ := by
        have := congrArg AugRibbon.toRibbon hhd
        simpa [augLeftOfMid_toRibbon] using this
      have hG₁' : G₁' = G₂' := by
        have htr : augLeftOfMid G₁' = augLeftOfMid G₂' := by
          have h := congrArg AugRibbon.transpose hlast'
          exact AugRibbon.ext (congrArg AugRibbon.V h) (congrArg AugRibbon.A h)
            (congrArg AugRibbon.B h) (congrArg AugRibbon.E h)
            (congrArg AugRibbon.F_miss h) (congrArg AugRibbon.Q_quasi h)
        have := congrArg AugRibbon.toRibbon htr
        simpa [augLeftOfMid_toRibbon] using this
      obtain ⟨hr, hU⟩ := chainFactorList_injective hmid
      exact ⟨by rw [hG₁, hG₁', hr], hU⟩

/-- `i`-th augmented ribbon factor of a valid depth-`j` chain item `x`. -/
@[expose]
def chainFactor {n j : ℕ} (x : ChainItem n) (hlen : x.1.1.length = j)
    (i : Fin (2 * j + 1)) : AugRibbon n :=
  (chainFactorList x.1.1 x.2)[i.1]'(by rw [chainFactorList_length, hlen]; exact i.2)

/-- List-indexing formula for `chainFactor`. -/
theorem chainFactor_eq {n j : ℕ} (x : ChainItem n) (hlen : x.1.1.length = j)
    (i : Fin (2 * j + 1)) :
    chainFactor x hlen i =
      (chainFactorList x.1.1 x.2)[i.1]'(by rw [chainFactorList_length, hlen]; exact i.2) := rfl

/-- `chainFactor` commutes with `mapPerm`. -/
theorem chainFactor_mapPerm {n j : ℕ} (σ : Equiv.Perm (Fin n)) (x : ChainItem n)
    (hlen : x.1.1.length = j) (i : Fin (2 * j + 1)) :
    chainFactor (x.mapPerm σ) (by simp [ChainItem.mapPerm, hlen]) i =
      (chainFactor x hlen i).mapPerm σ := by
  simp only [chainFactor, ChainItem.mapPerm]
  simp [chainFactorList_mapPerm]

/-- `chainFactor` is injective on `validChainItems n d D_V C j`. -/
theorem chainFactor_injective_on_valid {n d D_V C j : ℕ} {x₁ x₂ : ChainItem n}
    (hx₁ : x₁ ∈ validChainItems n d D_V C j) (hx₂ : x₂ ∈ validChainItems n d D_V C j)
    (h1 : x₁.1.1.length = j) (h2 : x₂.1.1.length = j)
    (hEq : ∀ i : Fin (2 * j + 1), chainFactor x₁ h1 i = chainFactor x₂ h2 i) :
    x₁ = x₂ := by
  have hlist : chainFactorList x₁.1.1 x₁.2 = chainFactorList x₂.1.1 x₂.2 := by
    apply List.ext_getElem
    · rw [chainFactorList_length, chainFactorList_length, h1, h2]
    · intro idx hi1 hi2
      have hlt : idx < 2 * j + 1 := by rw [chainFactorList_length, h1] at hi1; exact hi1
      exact hEq ⟨idx, hlt⟩
  obtain ⟨hps, hU⟩ := chainFactorList_injective hlist
  have hT₁ : x₁.2.toRibbon.midSkeleton = x₁.1.2 :=
    (mem_permMiddleOfMidSet_props (isValidMidIntChainSk_pieces
      (mem_validChainItems.mp hx₁).1).1 (mem_validChainItems.mp hx₁).2.2.1).2.1
  have hT₂ : x₂.2.toRibbon.midSkeleton = x₂.1.2 :=
    (mem_permMiddleOfMidSet_props (isValidMidIntChainSk_pieces
      (mem_validChainItems.mp hx₂).1).1 (mem_validChainItems.mp hx₂).2.2.1).2.1
  have hT : x₁.1.2 = x₂.1.2 := by rw [← hT₁, ← hT₂, hU]
  exact Prod.ext (Prod.ext hps hT) hU

/-- Middle factor at index `j` is `x.2` (`U`), left factors (`i < j`) are `augLeftOfMid G_r`, and
right factors (`i > j`) are `(augLeftOfMid G'_r).transpose`. -/
theorem chainFactorList_roles {n : ℕ} :
    ∀ (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n) (idx : ℕ)
      (hi : idx < (chainFactorList ps U).length),
      (idx = ps.length → (chainFactorList ps U)[idx] = U) ∧
      (idx < ps.length → ∃ q ∈ ps, (chainFactorList ps U)[idx] = augLeftOfMid q.1) ∧
      (ps.length < idx → ∃ q ∈ ps, (chainFactorList ps U)[idx] = (augLeftOfMid q.2).transpose)
  | [], U, idx, hi => by
      have h0 : idx = 0 := by simp [chainFactorList] at hi; omega
      subst h0; exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h, fun h ↦ by simp at h⟩
  | (G₀, G'₀) :: rest, U, idx, hi => by
      have hlen_r := chainFactorList_length rest U
      have hlen_c := chainFactorList_length ((G₀, G'₀) :: rest) U
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        have hEq' : idx = rest.length + 1 := by simpa using hEq
        subst hEq'
        simp only [chainFactorList, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by omega)]
        exact (chainFactorList_roles rest U rest.length (by omega)).1 rfl
      · intro hlt
        have hlt' : idx < rest.length + 1 := by simpa using hlt
        cases idx with
        | zero => exact ⟨(G₀, G'₀), List.mem_cons_self, rfl⟩
        | succ m =>
          simp only [chainFactorList, List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega)]
          obtain ⟨q, hq, hEq⟩ := (chainFactorList_roles rest U m (by omega)).2.1 (by omega)
          exact ⟨q, List.mem_cons_of_mem _ hq, hEq⟩
      · intro hgt
        have hgt' : rest.length + 1 < idx := by simpa using hgt
        cases idx with
        | zero => omega
        | succ m =>
          simp only [chainFactorList, List.cons_append, List.getElem_cons_succ]
          by_cases hm : m < (chainFactorList rest U).length
          · rw [List.getElem_append_left hm]
            obtain ⟨q, hq, hEq⟩ := (chainFactorList_roles rest U m hm).2.2 (by omega)
            exact ⟨q, List.mem_cons_of_mem _ hq, hEq⟩
          · rw [List.getElem_append_right (Nat.le_of_not_lt hm)]
            have hm0 : m - (chainFactorList rest U).length = 0 := by
              rw [hlen_c, List.length_cons] at hi; omega
            simp only [hm0, List.getElem_cons_zero]
            exact ⟨(G₀, G'₀), List.mem_cons_self, rfl⟩

/-- Adjacent factors in `chainFactorList` are boundary-composable, and the endpoints match
`augChainOfSk`. -/
theorem chainFactorList_composable {n d D_V C : ℕ} :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n} {U : AugRibbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ → U ∈ permMiddleOfMidSet T₀ →
      ((chainFactorList ps U)[0]'(by rw [chainFactorList_length]; omega)).A =
          (augChainOfSk ps U).A ∧
      ((chainFactorList ps U)[2 * ps.length]'(by rw [chainFactorList_length]; omega)).B =
          (augChainOfSk ps U).B ∧
      (∀ (i : ℕ) (hi : i + 1 < (chainFactorList ps U).length),
        ((chainFactorList ps U)[i]'(by omega)).B = ((chainFactorList ps U)[i + 1]'hi).A)
  | 0, ps, T₀, U, hval, _ => by
      obtain ⟨rfl, _, _⟩ := hval
      exact ⟨rfl, rfl, fun i hi ↦ by simp [chainFactorList] at hi⟩
  | j + 1, ps, T₀, U, hval, hU => by
      obtain ⟨G₀, G'₀, rest, rfl, hrest, _, _, hmid, _, _, _, _⟩ := hval
      obtain ⟨hA_ih, hB_ih, hcomp_ih⟩ := chainFactorList_composable hrest hU
      have hT₀sk := (isValidMidIntChainSk_pieces hrest).1
      have hsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
      have hvab := augChainOfSk_vab rest (congrArg Ribbon.V hsk) (congrArg Ribbon.A hsk)
        (congrArg Ribbon.B hsk)
      have hlen_r := chainFactorList_length rest U
      refine ⟨rfl, ?_, ?_⟩
      · have hidx : 2 * ((G₀, G'₀) :: rest).length = (2 * rest.length + 1) + 1 := by simp; omega
        have hlast_eq : (chainFactorList ((G₀, G'₀) :: rest) U)[2 * ((G₀, G'₀) :: rest).length]'(by
              rw [chainFactorList_length]; omega) = (augLeftOfMid G'₀).transpose := by
          have h1 : (chainFactorList ((G₀, G'₀) :: rest) U)[2 * ((G₀, G'₀) :: rest).length]'(by
                rw [chainFactorList_length]; omega) =
              (chainFactorList rest U ++ [(augLeftOfMid G'₀).transpose])[2 * rest.length + 1]'(by
                simp [hlen_r]) := by
            simp only [chainFactorList, List.cons_append, hidx, List.getElem_cons_succ]
          rw [h1, List.getElem_append_right (by omega)]
          have h0 : 2 * rest.length + 1 - (chainFactorList rest U).length = 0 := by omega
          simp [h0]
        rw [hlast_eq]; rfl
      · intro i hi
        cases i with
        | zero =>
          simp only [chainFactorList, List.cons_append, List.getElem_cons_zero,
            List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega), hA_ih, hvab.2.1]
          exact hmid.2.2.1
        | succ m =>
          simp only [chainFactorList, List.cons_append, List.getElem_cons_succ]
          by_cases hm : m + 1 < (chainFactorList rest U).length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hm]
            exact hcomp_ih m hm
          · have hm_eq : m = 2 * rest.length := by
              rw [chainFactorList_length, List.length_cons] at hi
              omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have h0 : m + 1 - (chainFactorList rest U).length = 0 := by omega
            have hR_eq : ([(augLeftOfMid G'₀).transpose][m + 1 -
                (chainFactorList rest U).length]'(by simp; omega)).A = G'₀.B := by
              simp [h0]
            rw [hR_eq]
            simp only [hm_eq, hB_ih, hvab.2.2]
            exact hmid.2.2.2.1

/-- All composed fields (`V`, `A`, `B`, `E`, `F_miss`, `Q_quasi`) of `augChainOfSk` equal the
aggregate over `chainFactor`. -/
theorem augChainOfSk_fields_eq_chainFactor {n d D_V C j : ℕ} {x : ChainItem n}
    (hx : x ∈ validChainItems n d D_V C j) (hlen : x.1.1.length = j) :
    (augChainOfSk x.1.1 x.2).V = Finset.univ.biUnion (fun i : Fin (2 * j + 1) ↦
        (chainFactor x hlen i).V) ∧
    (augChainOfSk x.1.1 x.2).A = (chainFactor x hlen 0).A ∧
    (augChainOfSk x.1.1 x.2).B = (chainFactor x hlen (Fin.last (2 * j))).B ∧
    (augChainOfSk x.1.1 x.2).E = ∑ i : Fin (2 * j + 1), (chainFactor x hlen i).E ∧
    (augChainOfSk x.1.1 x.2).F_miss = Finset.univ.biUnion (fun i : Fin (2 * j + 1) ↦
        (chainFactor x hlen i).F_miss) ∧
    (augChainOfSk x.1.1 x.2).Q_quasi = ∑ i : Fin (2 * j + 1), (chainFactor x hlen i).Q_quasi := by
  have hcomp := chainFactorList_composable (mem_validChainItems.mp hx).1
    (mem_validChainItems.mp hx).2.2.1
  have haux : ∀ (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n),
      (augChainOfSk ps U).V = (chainFactorList ps U).foldr (fun R acc ↦ R.V ∪ acc) ∅ ∧
      (augChainOfSk ps U).E = ((chainFactorList ps U).map AugRibbon.E).sum ∧
      (augChainOfSk ps U).F_miss = (chainFactorList ps U).foldr (fun R acc ↦ R.F_miss ∪ acc) ∅ ∧
      (augChainOfSk ps U).Q_quasi = ((chainFactorList ps U).map AugRibbon.Q_quasi).sum := by
    intro ps U
    induction ps with
    | nil => simp [augChainOfSk_eq, chainFactorList]
    | cons q rest ih =>
      obtain ⟨hV, hE, hF, hQ⟩ := ih
      have hfold : ∀ {α : Type} [DecidableEq α] (f : AugRibbon n → Finset α)
          (L : List (AugRibbon n)) (R : AugRibbon n),
          (L ++ [R]).foldr (fun X acc ↦ f X ∪ acc) ∅ =
            L.foldr (fun X acc ↦ f X ∪ acc) ∅ ∪ f R := by
        intro α _ f L R
        induction L with
        | nil => simp
        | cons a l ihl => simp [ihl, Finset.union_assoc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (augLeftOfMid q.1).V ∪ (augChainOfSk rest U).V ∪ (augLeftOfMid q.2).V = _
        simp only [chainFactorList, List.cons_append, List.foldr_cons, hfold, ← hV,
          AugRibbon.transpose_V,
            Finset.union_assoc]
      · change (augLeftOfMid q.1).E + (augChainOfSk rest U).E + (augLeftOfMid q.2).E = _
        simp only [chainFactorList, List.cons_append, List.map_cons, List.map_append,
          List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, add_zero, ← hE,
            AugRibbon.transpose_E,
            add_assoc]
      · change (augLeftOfMid q.1).F_miss ∪ (augChainOfSk rest U).F_miss ∪
            (augLeftOfMid q.2).F_miss = _
        simp only [chainFactorList, List.cons_append, List.foldr_cons, hfold, ← hF,
            AugRibbon.transpose_F_miss,
            Finset.union_assoc]
      · change (augLeftOfMid q.1).Q_quasi + (augChainOfSk rest U).Q_quasi +
            (augLeftOfMid q.2).Q_quasi = _
        simp only [chainFactorList, List.cons_append, List.map_cons, List.map_append,
          List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, add_zero, ← hQ,
            AugRibbon.transpose_Q_quasi,
            add_assoc]
  obtain ⟨hV, hE, hF, hQ⟩ := haux x.1.1 x.2
  have hfold_biUnion : ∀ {α : Type} [DecidableEq α] (f : AugRibbon n → Finset α)
      (L : List (AugRibbon n)) (m : ℕ) (hm : L.length = m),
      L.foldr (fun R acc ↦ f R ∪ acc) ∅ =
        Finset.univ.biUnion fun i : Fin m ↦ f (L[i.1]'(hm.symm ▸ i.2)) := by
    intro α _ f L m hm
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    have hmem : ∀ L' : List (AugRibbon n),
        a ∈ L'.foldr (fun R acc ↦ f R ∪ acc) ∅ ↔ ∃ R ∈ L', a ∈ f R := by
      intro L'; induction L' with
      | nil => simp
      | cons r ls ih => simp [Finset.mem_union, ih]
    rw [hmem]
    constructor
    · rintro ⟨R, hR, ha⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hR
      exact ⟨⟨idx, hm ▸ hidx⟩, ha⟩
    · rintro ⟨i, ha⟩
      exact ⟨L[i.1]'(hm.symm ▸ i.2), List.getElem_mem _, ha⟩
  have hsum_fin : ∀ {M : Type} [AddCommMonoid M] (f : AugRibbon n → M)
      (L : List (AugRibbon n)) (m : ℕ) (hm : L.length = m),
      (L.map f).sum = ∑ i : Fin m, f (L[i.1]'(hm.symm ▸ i.2)) := by
    intro M _ f L m hm
    subst hm
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  have hLlen : (chainFactorList x.1.1 x.2).length = 2 * j + 1 := by
    rw [chainFactorList_length, hlen]
  refine ⟨?_, hcomp.1.symm, ?_, ?_, ?_, ?_⟩
  · rw [hV]; exact hfold_biUnion AugRibbon.V _ _ hLlen
  · convert hcomp.2.1.symm using 2
    simp only [chainFactor, Fin.val_last]
    congr 1; omega
  · rw [hE]; exact hsum_fin AugRibbon.E _ _ hLlen
  · rw [hF]; exact hfold_biUnion AugRibbon.F_miss _ _ hLlen
  · rw [hQ]; exact hsum_fin AugRibbon.Q_quasi _ _ hLlen

/-- `stdWeight` is invariant under `AugRibbon.transpose`. -/
theorem stdWeight_transpose {n : ℕ} (k p : ℝ) (R : AugRibbon n) :
    stdWeight k p R.transpose = stdWeight k p R := by
  simp only [stdWeight_eq, AugRibbon.mFactor_eq, ribbonCoeff_eq]
  simp only [AugRibbon.transpose_V, AugRibbon.transpose_A, AugRibbon.transpose_B,
    AugRibbon.transpose_E,
    AugRibbon.toRibbon_V, AugRibbon.toRibbon_E, AugRibbon.toRibbon_A, AugRibbon.toRibbon_B,
    Finset.inter_comm, Finset.union_comm,
    add_comm]

/-- Uniform conditioned-weight upper bound along any valid `10`-sparse chain:
`|chainCondWeight| ≤ 2^{2j+1} * ∏_i |stdWeight (chainFactor i)|`. -/
theorem chainCondWeight_abs_le {n d D_V C j : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1) {x : ChainItem n}
    (hx : x ∈ validChainItems n d D_V C j) (hlen : x.1.1.length = j) :
    |chainCondWeight n d D_V C k p x.1.1 x.1.2 x.2| ≤
      (2 : ℝ) ^ (2 * j + 1) * ∏ i : Fin (2 * j + 1), |stdWeight k p (chainFactor x hlen i)| := by
  have haux : ∀ {m : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n} {U : AugRibbon n},
      IsValidMidIntChainSk n d D_V C m ps T₀ →
      (∀ q ∈ ps, (augLeftOfMid q.1).IsSparse 10 ∧ (augLeftOfMid q.2).IsSparse 10) →
      U ∈ permMiddleOfMidSet T₀ → U.IsSparse 10 →
      |chainCondWeight n d D_V C k p ps T₀ U| ≤
        (2 : ℝ) ^ (2 * m + 1) * ((chainFactorList ps U).map fun R ↦ |stdWeight k p R|).prod := by
    intro m
    induction m with
    | zero =>
      intro ps T₀ U hval _ hU hUsp
      obtain ⟨rfl, hT₀v, hT₀cap⟩ := hval
      have hUmem : U ∈ augMiddleSet n d D_V C := by
        classical
        exact Finset.mem_biUnion.mpr ⟨T₀, Finset.mem_filter.mpr ⟨hT₀v, hT₀cap⟩, hU⟩
      have hdiff := middleCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hUmem hUsp
      have htri : |middleCondWeight n d D_V C k p U| - |stdWeight k p U| ≤
          |middleCondWeight n d D_V C k p U - stdWeight k p U| := abs_sub_abs_le_abs_sub _ _
      simp only [chainCondWeight_nil, chainFactorList, List.map_singleton,
        List.prod_singleton,
        mul_zero, zero_add, pow_one]
      nlinarith [abs_nonneg (stdWeight k p U)]
    | succ m ih =>
      intro ps T₀ U hval hsp hU hUsp
      obtain ⟨G₀, G'₀, rest, rfl, hrest, hG₀, hG'₀, hmid, _, _, hcap1, hcap2⟩ := hval
      have hih := ih hrest (fun q hq ↦ hsp q (List.mem_cons_of_mem _ hq)) hU hUsp
      obtain ⟨hG₀sp, hG'₀sp⟩ := hsp (G₀, G'₀) List.mem_cons_self
      have hG₀mem : augLeftOfMid G₀ ∈
          augMidIntSet n d D_V C (leftIntersectVerts G₀ (chainRibbon rest T₀) G'₀) := by
        classical
        exact Finset.mem_image.mpr ⟨G₀,
          Finset.mem_filter.mpr ⟨hG₀, hmid.2.2.2.2.1, hcap1⟩, rfl⟩
      have hG'₀mem : augLeftOfMid G'₀ ∈
          augMidIntSet n d D_V C (rightIntersectVerts G₀ (chainRibbon rest T₀) G'₀) := by
        classical
        exact Finset.mem_image.mpr ⟨G'₀,
          Finset.mem_filter.mpr ⟨hG'₀, hmid.2.2.2.2.2.1, hcap2⟩, rfl⟩
      have hL : |midIntCondWeight n d D_V C (leftIntersectVerts G₀ (chainRibbon rest T₀) G'₀)
            k p (augLeftOfMid G₀)| ≤ 2 * |stdWeight k p (augLeftOfMid G₀)| := by
        have hd := midIntCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hG₀mem hG₀sp
        have ht := abs_sub_abs_le_abs_sub
          (midIntCondWeight n d D_V C (leftIntersectVerts G₀ (chainRibbon rest T₀) G'₀)
            k p (augLeftOfMid G₀)) (stdWeight k p (augLeftOfMid G₀))
        nlinarith [abs_nonneg (stdWeight k p (augLeftOfMid G₀))]
      have hR : |midIntCondWeight n d D_V C (rightIntersectVerts G₀ (chainRibbon rest T₀) G'₀)
            k p (augLeftOfMid G'₀)| ≤ 2 * |stdWeight k p (augLeftOfMid G'₀)| := by
        have hd := midIntCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hG'₀mem hG'₀sp
        have ht := abs_sub_abs_le_abs_sub
          (midIntCondWeight n d D_V C (rightIntersectVerts G₀ (chainRibbon rest T₀) G'₀)
            k p (augLeftOfMid G'₀)) (stdWeight k p (augLeftOfMid G'₀))
        nlinarith [abs_nonneg (stdWeight k p (augLeftOfMid G'₀))]
      have hprod_nn : 0 ≤ ((chainFactorList rest U).map fun R ↦ |stdWeight k p R|).prod :=
        List.prod_nonneg fun r hr ↦ by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact abs_nonneg _
      have hL_nn : 0 ≤ 2 * |stdWeight k p (augLeftOfMid G₀)| := by positivity
      have hM_nn : 0 ≤ (2 : ℝ) ^ (2 * m + 1) *
          ((chainFactorList rest U).map fun R ↦ |stdWeight k p R|).prod :=
        mul_nonneg (by positivity) hprod_nn
      simp only [chainCondWeight_cons, abs_mul, chainFactorList,
        List.cons_append, List.map_cons,
        List.map_append, List.map_nil, List.prod_cons, List.prod_append, List.prod_nil, mul_one,
        stdWeight_transpose]
      calc _ ≤ (2 * |stdWeight k p (augLeftOfMid G₀)|) *
            ((2 : ℝ) ^ (2 * m +
              1) * ((chainFactorList rest U).map fun R ↦ |stdWeight k p R|).prod) *
            (2 * |stdWeight k p (augLeftOfMid G'₀)|) := by
            refine mul_le_mul (mul_le_mul hL hih (abs_nonneg _) hL_nn) hR
              (abs_nonneg _) (mul_nonneg hL_nn hM_nn)
        _ = (2 : ℝ) ^ (2 * (m + 1) + 1) *
            (|stdWeight k p (augLeftOfMid G₀)| *
              (((chainFactorList rest U).map fun R ↦ |stdWeight k p R|).prod *
                |stdWeight k p (augLeftOfMid G'₀)|)) := by
            rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]; norm_num; ring
  obtain ⟨hval, hsp, hU, hUsp⟩ := mem_validChainItems.mp hx
  have h1 := haux hval hsp hU hUsp
  have hLlen : (chainFactorList x.1.1 x.2).length = 2 * j + 1 := by
    rw [chainFactorList_length, hlen]
  have hprod : ((chainFactorList x.1.1 x.2).map fun R ↦ |stdWeight k p R|).prod =
      ∏ i : Fin (2 * j + 1), |stdWeight k p (chainFactor x hlen i)| := by
    rw [← List.prod_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [hLlen]
    · intro idx hi1 hi2
      simp only [List.getElem_map, List.getElem_ofFn, chainFactor]
  rwa [hprod] at h1

/-! ### Induced `AugIntersectionPattern` from Factor Embeddings -/

/-- Intersection pattern `AugIntersectionPattern α` induced by a composable tuple of embeddings
`φ : ∀ i, Fin (α i).v ↪ Fin n`. -/
noncomputable def patternOfEmbeds {m n : ℕ} (α : Fin (m + 1) → AugShape)
    (φ : ∀ i : Fin (m + 1), Fin (α i).v ↪ Fin n)
    (hbd : ∀ r : Fin m, ((α r.castSucc).embed (φ r.castSucc)).B =
      ((α r.succ).embed (φ r.succ)).A) : AugIntersectionPattern α := by
  classical
  let Φ : VertSum (fun i ↦ (α i).toShape) → Fin n := fun z ↦ φ z.1 z.2
  let part := Finpartition.ofSetoid (Setoid.ker Φ)
  have hker : ∀ z₁ z₂, part.part z₁ = part.part z₂ ↔ Φ z₁ = Φ z₂ := fun z₁ z₂ ↦ by
    rw [← part.mem_part_iff_part_eq_part (Finset.mem_univ z₁) (Finset.mem_univ z₂),
      Finpartition.mem_part_ofSetoid_iff_rel]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  refine ⟨part, fun i u v h ↦ (φ i).injective ((hker _ _).mp h), fun r ↦ ?_⟩
  ext B; simp only [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hm : φ r.castSucc v ∈ ((α r.succ).embed (φ r.succ)).A := by
      rw [← hbd r]; exact Finset.mem_map.mpr ⟨v, hv, rfl⟩
    obtain ⟨u, hu, hEq⟩ := Finset.mem_map.mp hm
    exact ⟨u, hu, (hker _ _).mpr hEq⟩
  · rintro ⟨u, hu, rfl⟩
    have hm : φ r.succ u ∈ ((α r.castSucc).embed (φ r.castSucc)).B := by
      rw [hbd r]; exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
    obtain ⟨v, hv, hEq⟩ := Finset.mem_map.mp hm
    exact ⟨v, hv, (hker _ _).mpr hEq⟩

/-- Induced embedding `Fin (patternOfEmbeds α φ hbd).toAugShape.v ↪ Fin n`. -/
noncomputable def patternOfEmbedsMap {m n : ℕ} (α : Fin (m + 1) → AugShape)
    (φ : ∀ i : Fin (m + 1), Fin (α i).v ↪ Fin n)
    (hbd : ∀ r : Fin m, ((α r.castSucc).embed (φ r.castSucc)).B =
      ((α r.succ).embed (φ r.succ)).A) :
    Fin (patternOfEmbeds α φ hbd).toAugShape.v ↪ Fin n := by
  classical
  set P := patternOfEmbeds α φ hbd
  let Φ : VertSum (fun i ↦ (α i).toShape) → Fin n := fun z ↦ φ z.1 z.2
  have hker : ∀ z₁ z₂, P.part.part z₁ = P.part.part z₂ ↔ Φ z₁ = Φ z₂ := fun z₁ z₂ ↦ by
    simp only [P, patternOfEmbeds]
    rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ z₁) (Finset.mem_univ z₂),
      Finpartition.mem_part_ofSetoid_iff_rel]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  let f : Fin P.toAugShape.v → Fin n := fun b ↦
    Φ (Classical.choose (P.part.part_surjOn (P.augBlockEquiv.symm b).2))
  have hf_inj : Function.Injective f := fun b₁ b₂ hEq ↦ by
    have h1 := (Classical.choose_spec (P.part.part_surjOn (P.augBlockEquiv.symm b₁).2)).2
    have h2 := (Classical.choose_spec (P.part.part_surjOn (P.augBlockEquiv.symm b₂).2)).2
    have hpeq : (P.augBlockEquiv.symm b₁).1 = (P.augBlockEquiv.symm b₂).1 := by
      rw [← h1, ← h2]; exact (hker _ _).mpr hEq
    exact P.augBlockEquiv.symm.injective (Subtype.ext hpeq)
  exact ⟨f, hf_inj⟩

/-- `patternOfEmbedsMap` pulls back along `P.augFactorEmbed i` to `φ i`. -/
theorem patternOfEmbedsMap_comp {m n : ℕ} (α : Fin (m + 1) → AugShape)
    (φ : ∀ i : Fin (m + 1), Fin (α i).v ↪ Fin n)
    (hbd : ∀ r : Fin m, ((α r.castSucc).embed (φ r.castSucc)).B =
      ((α r.succ).embed (φ r.succ)).A)
    (i : Fin (m + 1)) (u : Fin (α i).v) :
    patternOfEmbedsMap α φ hbd ((patternOfEmbeds α φ hbd).augFactorEmbed i u) = φ i u := by
  classical
  dsimp only [patternOfEmbedsMap, Function.Embedding.coeFn_mk]
  set P := patternOfEmbeds α φ hbd
  let Φ : VertSum (fun k ↦ (α k).toShape) → Fin n := fun z ↦ φ z.1 z.2
  have hker : ∀ z₁ z₂, P.part.part z₁ = P.part.part z₂ ↔ Φ z₁ = Φ z₂ := fun z₁ z₂ ↦ by
    simp only [P, patternOfEmbeds]
    rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ z₁) (Finset.mem_univ z₂),
      Finpartition.mem_part_ofSetoid_iff_rel]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  have hspec := (Classical.choose_spec
    (P.part.part_surjOn (P.augBlockEquiv.symm (P.augFactorEmbed i u)).2)).2
  have hpart_eq : (P.augBlockEquiv.symm (P.augFactorEmbed i u)).1 = P.part.part ⟨i, u⟩ := by
    rw [AugIntersectionPattern.augFactorEmbed_apply, Equiv.symm_apply_apply]
  exact (hker _ ⟨i, u⟩).mp (hspec.trans hpart_eq)

/-- Embedding `P.toAugShape` along `patternOfEmbedsMap` equals `augChainOfSk x.1.1 x.2`. -/
theorem patternOfEmbeds_embed_eq_augChainOfSk {n d D_V C j : ℕ} {x : ChainItem n}
    (hx : x ∈ validChainItems n d D_V C j) (hlen : x.1.1.length = j)
    (α : Fin (2 * j + 1) → AugShape)
    (φ : ∀ i : Fin (2 * j + 1), Fin (α i).v ↪ Fin n)
    (hφ : ∀ i : Fin (2 * j + 1), (α i).embed (φ i) = chainFactor x hlen i) :
    let hbd : ∀ r : Fin (2 * j), ((α r.castSucc).embed (φ r.castSucc)).B =
        ((α r.succ).embed (φ r.succ)).A := fun r ↦ by
      rw [hφ, hφ]
      exact (chainFactorList_composable (mem_validChainItems.mp hx).1
        (mem_validChainItems.mp hx).2.2.1).2.2 r.1
        (by rw [chainFactorList_length, hlen]; omega)
    (patternOfEmbeds α φ hbd).toAugShape.embed (patternOfEmbedsMap α φ hbd) =
      augChainOfSk x.1.1 x.2 := by
  intro hbd
  set P := patternOfEmbeds α φ hbd
  set ψ : Fin P.part.parts.card ↪ Fin n := patternOfEmbedsMap α φ hbd
  have hcomp : ∀ i : Fin (2 * j + 1), (P.augFactorEmbed i).trans ψ = φ i := fun i ↦
    Function.Embedding.ext (patternOfEmbedsMap_comp α φ hbd i)
  have hcompE : ∀ i : Fin (2 * j + 1),
      (mapNonDiagEdgeEmb (P.augFactorEmbed i)).trans (mapNonDiagEdgeEmb ψ) =
        mapNonDiagEdgeEmb (φ i) := fun i ↦
    Function.Embedding.ext fun e ↦ by
      change mapNonDiagEdge ψ (mapNonDiagEdge (P.augFactorEmbed i) e) = mapNonDiagEdge (φ i) e
      rw [← mapNonDiagEdge_trans, hcomp i]
  obtain ⟨hV, hA, hB, hE, hF, hQ⟩ := augChainOfSk_fields_eq_chainFactor hx hlen
  apply AugRibbon.ext
  · rw [hV]; ext v
    change v ∈ (Finset.univ : Finset (Fin P.part.parts.card)).map ψ ↔ _
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨i, u, rfl⟩ := P.exists_augFactorEmbed_eq b
      refine ⟨i, ?_⟩
      rw [← hφ i]
      exact Finset.mem_map.mpr ⟨u, Finset.mem_univ _, (patternOfEmbedsMap_comp α φ hbd i u).symm⟩
    · rintro ⟨i, hv⟩
      rw [← hφ i] at hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
      exact ⟨P.augFactorEmbed i u, patternOfEmbedsMap_comp α φ hbd i u⟩
  · rw [hA, ← hφ 0]
    change ((α 0).U.map (P.augFactorEmbed 0)).map ψ = (α 0).U.map (φ 0)
    rw [Finset.map_map, hcomp 0]
  · rw [hB, ← hφ (Fin.last (2 * j))]
    change ((α (Fin.last (2 * j))).V.map (P.augFactorEmbed (Fin.last (2 * j)))).map ψ =
      (α (Fin.last (2 * j))).V.map (φ (Fin.last (2 * j)))
    rw [Finset.map_map, hcomp (Fin.last (2 * j))]
  · rw [hE]
    change (∑ i : Fin (2 * j + 1), (α i).E.map (mapNonDiagEdge (P.augFactorEmbed i))).map
        (mapNonDiagEdge ψ) = ∑ i : Fin (2 * j + 1), (chainFactor x hlen i).E
    have hms : ∀ (s : Finset (Fin (2 * j + 1)))
        (f : Fin (2 * j + 1) → Multiset (NonDiagEdge P.part.parts.card)),
        (∑ i ∈ s, f i).map (mapNonDiagEdge ψ) = ∑ i ∈ s, (f i).map (mapNonDiagEdge ψ) := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]
    rw [hms Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hφ i, Multiset.map_map]
    have hfn : mapNonDiagEdge ψ ∘ mapNonDiagEdge (P.augFactorEmbed i) =
        mapNonDiagEdge (φ i) := by
      funext e; exact congrArg (fun g : _ ↪ _ ↦ g e) (hcompE i)
    rw [hfn]; rfl
  · rw [hF]; ext e
    change e ∈ (Finset.univ.biUnion fun i : Fin (2 * j + 1) ↦
        (α i).F_miss.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))).map
          (mapNonDiagEdgeEmb ψ) ↔ _
    simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, e₀, he₀, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      rw [← hφ i]
      exact Finset.mem_map.mpr ⟨e₀, he₀, (congrArg (fun g : _ ↪ _ ↦ g e₀) (hcompE i)).symm⟩
    · rintro ⟨i, he⟩
      rw [← hφ i] at he
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
      exact ⟨mapNonDiagEdgeEmb (P.augFactorEmbed i) e₀, ⟨i, e₀, he₀, rfl⟩,
        congrArg (fun g : _ ↪ _ ↦ g e₀) (hcompE i)⟩
  · rw [hQ]
    change (∑ i : Fin (2 * j + 1), (α i).Q_quasi.map
          fun S ↦ S.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))).map
        (fun S ↦ S.map (mapNonDiagEdgeEmb ψ)) =
      ∑ i : Fin (2 * j + 1), (chainFactor x hlen i).Q_quasi
    have hms : ∀ (s : Finset (Fin (2 * j + 1)))
        (f : Fin (2 * j + 1) → Multiset (Finset (NonDiagEdge P.part.parts.card))),
        (∑ i ∈ s, f i).map (fun S ↦ S.map (mapNonDiagEdgeEmb ψ)) =
          ∑ i ∈ s, (f i).map (fun S ↦ S.map (mapNonDiagEdgeEmb ψ)) := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]
    rw [hms Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hφ i, Multiset.map_map]
    refine Multiset.map_congr rfl fun S _ ↦ ?_
    simp only [Function.comp_apply, Finset.map_map, hcompE i]

/-- Helper: any two injections `Fin k ↪ Fin n` are conjugate by a permutation of `Fin n`. -/
private lemma exists_perm_trans_eq' {k n : ℕ} (φ₀ φ₁ : Fin k ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), φ₀.trans σ.toEmbedding = φ₁ := by
  classical
  let S₀ : Finset (Fin n) := Finset.univ.map φ₀
  let S₁ : Finset (Fin n) := Finset.univ.map φ₁
  have hcomp : (Finset.univ \ S₀).card = (Finset.univ \ S₁).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [S₀, S₁]
  let eOut : {x : Fin n // x ∈ Finset.univ \ S₀} ≃ {x : Fin n // x ∈ Finset.univ \ S₁} :=
    Finset.equivOfCardEq hcomp
  let f : Fin n → Fin n := fun x ↦
    if hx : x ∈ S₀ then φ₁ (Classical.choose (Finset.mem_map.mp hx))
    else (eOut ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
  have hfinj : Function.Injective f := by
    intro x y hxy; dsimp only [f] at hxy
    by_cases hx : x ∈ S₀ <;> by_cases hy : y ∈ S₀
    · simp only [hx, hy, ↓reduceDIte] at hxy
      rw [← (Classical.choose_spec (Finset.mem_map.mp hx)).2,
        ← (Classical.choose_spec (Finset.mem_map.mp hy)).2, φ₁.injective hxy]
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hmem : φ₁ (Classical.choose (Finset.mem_map.mp hx)) ∈ S₁ :=
        Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
      rw [hxy] at hmem; exact ((Finset.mem_sdiff.mp (eOut _).2).2 hmem).elim
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hmem : φ₁ (Classical.choose (Finset.mem_map.mp hy)) ∈ S₁ :=
        Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
      rw [← hxy] at hmem; exact ((Finset.mem_sdiff.mp (eOut _).2).2 hmem).elim
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (eOut.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_⟩
  ext i
  have hi : φ₀ i ∈ S₀ := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.ofBijective_apply,
    f, hi, ↓reduceDIte]
  rw [φ₀.injective (Classical.choose_spec (Finset.mem_map.mp hi)).2]

/-- If two valid chain items `x₁, x₂` realize the same factor shapes `α` with `PatternEquiv`
induced patterns, then `x₁` and `x₂` lie in the same `Equiv.Perm (Fin n)`-orbit. -/
theorem chain_perm_conj_of_patternEquiv {n d D_V C j : ℕ} {x₁ x₂ : ChainItem n}
    (hx₁ : x₁ ∈ validChainItems n d D_V C j) (hx₂ : x₂ ∈ validChainItems n d D_V C j)
    (h1 : x₁.1.1.length = j) (h2 : x₂.1.1.length = j)
    (α : Fin (2 * j + 1) → AugShape)
    (φ₁ φ₂ : ∀ i : Fin (2 * j + 1), Fin (α i).v ↪ Fin n)
    (hφ₁ : ∀ i, (α i).embed (φ₁ i) = chainFactor x₁ h1 i)
    (hφ₂ : ∀ i, (α i).embed (φ₂ i) = chainFactor x₂ h2 i)
    (hbd₁ : ∀ r : Fin (2 * j), ((α r.castSucc).embed (φ₁ r.castSucc)).B =
      ((α r.succ).embed (φ₁ r.succ)).A)
    (hbd₂ : ∀ r : Fin (2 * j), ((α r.castSucc).embed (φ₂ r.castSucc)).B =
      ((α r.succ).embed (φ₂ r.succ)).A)
    (heq : AugIntersectionPattern.PatternEquiv (patternOfEmbeds α φ₁ hbd₁)
      (patternOfEmbeds α φ₂ hbd₂)) :
    ∃ σ : Equiv.Perm (Fin n), x₁.mapPerm σ = x₂ := by
  classical
  obtain ⟨g, hg⟩ := (AugIntersectionPattern.patternEquiv_iff _ _).mp heq
  let φ₁' : ∀ i : Fin (2 * j + 1), Fin (α i).v ↪ Fin n := fun i ↦ (g i).1.toEmbedding.trans (φ₁ i)
  have hφ₁' : ∀ i, (α i).embed (φ₁' i) = chainFactor x₁ h1 i := fun i ↦ by
    rw [← hφ₁ i]
    exact ((α i).embed_eq_embed_iff (φ₁' i) (φ₁ i)).mpr ⟨g i, rfl⟩
  have hbd₁' : ∀ r : Fin (2 * j), ((α r.castSucc).embed (φ₁' r.castSucc)).B =
      ((α r.succ).embed (φ₁' r.succ)).A := fun r ↦ by
    rw [hφ₁', hφ₁', ← hφ₁, ← hφ₁]; exact hbd₁ r
  have hPeq : patternOfEmbeds α φ₁' hbd₁' = patternOfEmbeds α φ₂ hbd₂ := by
    rw [← hg]
    have hker : ∀ z₁ z₂ : VertSum (fun i ↦ (α i).toShape),
        (patternOfEmbeds α φ₁' hbd₁').part.part z₁ = (patternOfEmbeds α φ₁' hbd₁').part.part z₂ ↔
        (AugIntersectionPattern.actPattern g (patternOfEmbeds α φ₁ hbd₁)).part.part z₁ =
          (AugIntersectionPattern.actPattern g (patternOfEmbeds α φ₁ hbd₁)).part.part z₂ := by
      intro z₁ z₂
      rw [AugIntersectionPattern.actPattern_part_eq_iff]
      simp only [patternOfEmbeds]
      rw [← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ z₁) (Finset.mem_univ z₂),
        Finpartition.mem_part_ofSetoid_iff_rel,
        ← Finpartition.mem_part_iff_part_eq_part _ (Finset.mem_univ _) (Finset.mem_univ _),
        Finpartition.mem_part_ofSetoid_iff_rel]
      rfl
    ext1; apply Finpartition.ext; ext B
    have hpeq : ∀ z, (patternOfEmbeds α φ₁' hbd₁').part.part z =
        (AugIntersectionPattern.actPattern g (patternOfEmbeds α φ₁ hbd₁)).part.part z := fun z ↦ by
      ext y
      have h1 := (patternOfEmbeds α φ₁' hbd₁').part.mem_part_iff_part_eq_part
        (Finset.mem_univ y) (Finset.mem_univ z)
      have h2 := (AugIntersectionPattern.actPattern g
        (patternOfEmbeds α φ₁ hbd₁)).part.mem_part_iff_part_eq_part
        (Finset.mem_univ y) (Finset.mem_univ z)
      rw [h1, h2]
      exact hker y z
    constructor <;> intro hB
    · obtain ⟨z, _, rfl⟩ := (patternOfEmbeds α φ₁' hbd₁').part.part_surjOn hB
      rw [hpeq z]
      exact (AugIntersectionPattern.actPattern g _).part.part_mem.mpr (Finset.mem_univ z)
    · obtain ⟨z, _, rfl⟩ := (AugIntersectionPattern.actPattern g _).part.part_surjOn hB
      rw [← hpeq z]
      exact (patternOfEmbeds α φ₁' hbd₁').part.part_mem.mpr (Finset.mem_univ z)
  let ψ₁ : Fin (patternOfEmbeds α φ₂ hbd₂).toAugShape.v ↪ Fin n :=
    (Fin.castOrderIso (congrArg (fun P ↦ P.toAugShape.v) hPeq.symm)).toEquiv.toEmbedding.trans
      (patternOfEmbedsMap α φ₁' hbd₁')
  let ψ₂ := patternOfEmbedsMap α φ₂ hbd₂
  obtain ⟨σ, hσ⟩ := exists_perm_trans_eq' ψ₁ ψ₂
  refine ⟨σ, chainFactor_injective_on_valid ((mem_validChainItems_mapPerm σ x₁).mpr hx₁) hx₂
    (by simp [ChainItem.mapPerm, h1]) h2 fun i ↦ ?_⟩
  rw [chainFactor_mapPerm (hlen := h1), ← hφ₁' i, ← hφ₂ i, AugShape.embed_mapPerm]
  congr 1
  apply Function.Embedding.ext
  intro u
  have hcast : ∀ {P₁ P₂ : AugIntersectionPattern α} (h : P₁ = P₂)
      (ψ₁ : Fin P₁.toAugShape.v ↪ Fin n) (i : Fin (2 * j + 1)) (u : Fin (α i).v),
      ((Fin.castOrderIso (congrArg (fun P ↦ P.toAugShape.v) h.symm)).toEquiv.toEmbedding.trans ψ₁)
        (P₂.augFactorEmbed i u) = ψ₁ (P₁.augFactorEmbed i u) := by
    rintro P₁ _ rfl ψ₁ i u; rfl
  have h1' : ψ₁ ((patternOfEmbeds α φ₂ hbd₂).augFactorEmbed i u) = φ₁' i u := by
    dsimp only [ψ₁]
    rw [hcast hPeq (patternOfEmbedsMap α φ₁' hbd₁') i u, patternOfEmbedsMap_comp]
  have h2' : ψ₂ ((patternOfEmbeds α φ₂ hbd₂).augFactorEmbed i u) = φ₂ i u :=
    patternOfEmbedsMap_comp α φ₂ hbd₂ i u
  have h3' := congrArg (fun f : _ ↪ _ ↦ f ((patternOfEmbeds α φ₂ hbd₂).augFactorEmbed i u)) hσ
  change σ (ψ₁ ((patternOfEmbeds α φ₂ hbd₂).augFactorEmbed i u)) =
    ψ₂ ((patternOfEmbeds α φ₂ hbd₂).augFactorEmbed i u) at h3'
  rw [h1', h2'] at h3'
  exact h3'

end Papers.arxiv_2111_09250
