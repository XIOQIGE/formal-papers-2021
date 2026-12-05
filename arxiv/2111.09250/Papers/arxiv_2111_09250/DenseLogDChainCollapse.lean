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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditioned Chain-Item Collapse and Dense Pattern Denominator (`thm:informal-logd`)

Equivariant orbit-tuple and intersection-pattern collapse for unconditioned middle-intersection
chains (`augDecompF` and `chainSlice`), without any sparsity filter, together with the dense-regime
budget denominator `densePatDenom`, its inverse-sum bound `≤ 1`, the unconditioned Fourier-edge
bound `|E(τ)| ≤ 2 * D_V * E_sum`, and active-linearization transport.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Unconditioned Chain Items and `chainStdWeight` -/

/-- All unconditioned valid chain items `((ps, T₀), U)` at depth `j` (no sparsity filter). -/
@[expose] noncomputable def fullChainItems (n d D_V C j : ℕ) : Finset (ChainItem n) := by
  classical
  exact (validMidIntChainsSk n d D_V C j).biUnion fun c₀ ↦
    (permMiddleOfMidSet c₀.2).map ⟨fun U ↦ (c₀, U), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

/-- Membership characterization for `fullChainItems`. -/
theorem mem_fullChainItems {n d D_V C j : ℕ} {x : ChainItem n} :
    x ∈ fullChainItems n d D_V C j ↔
      IsValidMidIntChainSk n d D_V C j x.1.1 x.1.2 ∧ x.2 ∈ permMiddleOfMidSet x.1.2 := by
  classical
  rcases x with ⟨c₀, U⟩
  unfold fullChainItems
  simp only [Finset.mem_biUnion, Finset.mem_map, mem_validMidIntChainsSk]
  constructor
  · rintro ⟨c₁, hval, U₁, hU₁, hEq⟩; cases hEq; exact ⟨hval, hU₁⟩
  · rintro ⟨hval, hU⟩; exact ⟨c₀, hval, U, hU, rfl⟩

/-- `fullChainItems` is `Equiv.Perm (Fin n)`-invariant. -/
theorem mem_fullChainItems_mapPerm {n d D_V C j : ℕ} (σ : Equiv.Perm (Fin n)) (x : ChainItem n) :
    x.mapPerm σ ∈ fullChainItems n d D_V C j ↔ x ∈ fullChainItems n d D_V C j := by
  simp only [mem_fullChainItems, ChainItem.mapPerm_eq, isValidMidIntChainSk_mapPerm,
    mem_permMiddleOfMidSet_mapPerm]

/-- Product of unconditioned standard weights along a chain `(ps, U)`. -/
@[expose] noncomputable def chainStdWeight {n : ℕ} (k p : ℝ) :
    List (Ribbon n × Ribbon n) → AugRibbon n → ℝ
  | [], U => stdWeight k p U
  | (G₀, G'₀) :: rest, U =>
      stdWeight k p (augLeftOfMid G₀) * chainStdWeight k p rest U *
        stdWeight k p (augLeftOfMid G'₀)

/-- `chainStdWeight` is `Equiv.Perm (Fin n)`-invariant. -/
theorem chainStdWeight_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k p : ℝ)
    (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n) :
    chainStdWeight k p (ps.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (U.mapPerm σ) =
      chainStdWeight k p ps U := by
  induction ps with
  | nil => exact stdWeight_mapPerm σ k p U
  | cons q rest ih =>
    simp only [List.map_cons, chainStdWeight, augLeftOfMid_mapPerm σ, stdWeight_mapPerm, ih]

/-- `chainStdWeight` equals the product of `stdWeight` over `chainFactor`. -/
theorem chainStdWeight_eq_prod {n j : ℕ} (k p : ℝ) {x : ChainItem n} (hlen : x.1.1.length = j) :
    chainStdWeight k p x.1.1 x.2 =
      ∏ i : Fin (2 * j + 1), stdWeight k p (chainFactor x hlen i) := by
  have haux : ∀ (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n),
      chainStdWeight k p ps U = ((chainFactorList ps U).map fun R ↦ stdWeight k p R).prod := by
    intro ps U; induction ps with
    | nil => simp [chainStdWeight]
    | cons q rest ih =>
      rcases q with ⟨G₀, G'₀⟩
      simp only [chainStdWeight, chainFactorList_cons, List.map_cons, List.map_append,
        List.map_nil, List.prod_cons, List.prod_append, List.prod_nil, mul_one,
        stdWeight_transpose, ih]
  rw [haux, ← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [chainFactorList_length, hlen]
  · intro idx hi1 hi2; simp only [List.getElem_map, List.getElem_ofFn, chainFactor_eq]

/-- Nonnegativity of `chainStdWeight` when `0 < p < 1` and `0 ≤ k`. -/
theorem chainStdWeight_nonneg {n : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hk : 0 ≤ k)
    (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n) :
    0 ≤ chainStdWeight k p ps U := by
  induction ps with
  | nil => exact stdWeight_nonneg hp0 hp1 hk U
  | cons q rest ih =>
    simp only [chainStdWeight]
    exact mul_nonneg (mul_nonneg (stdWeight_nonneg hp0 hp1 hk _) ih)
      (stdWeight_nonneg hp0 hp1 hk _)

/-- Exact expansion of unconditioned `augChainMat` into composed augmented ribbons. -/
theorem augChainMat_eq_sum_augChain {n d D_V C : ℕ} (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      augChainMat n d k p ω ps T₀ =
        ∑ U ∈ permMiddleOfMidSet T₀,
          chainStdWeight k p ps U • (augChainOfSk ps U).subMatrix d p ω
  | 0, ps, T₀, hval => by obtain ⟨rfl, _, _⟩ := hval; rfl
  | j + 1, ps, T₀, hval => by
      classical
      obtain ⟨G₀, G'₀, rest₀, rfl, hrest, hG₀, hG'₀, hmid, _, _, _, _⟩ := hval
      have hih := augChainMat_eq_sum_augChain k p ω hrest
      have hT₀sk := (isValidMidIntChainSk_pieces hrest).1
      have hG₀B : G₀.B.card ≤ d :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG₀).1).1).2.2.1
      have hG'₀B : G'₀.B.card ≤ d :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG'₀).1).1).2.2.1
      simp only [augChainMat_cons, hih, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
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
      congr 1; simp only [chainStdWeight, stdWeight_eq]
      change _ = (AugRibbon.mFactor p G₀ * ribbonCoeff k p G₀) *
        chainStdWeight k p rest₀ U * (AugRibbon.mFactor p G'₀ * ribbonCoeff k p G'₀)
      ring

/-- Exact expansion of unconditioned `augDecompF` as a sum over `fullChainItems`. -/
theorem augDecompF_eq_sum_fullChainItems (n d D_V C j : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    augDecompF n d D_V C j k p ω =
      ∑ x ∈ fullChainItems n d D_V C j,
        chainStdWeight k p x.1.1 x.2 • (augChainOfSk x.1.1 x.2).subMatrix d p ω := by
  classical
  unfold fullChainItems; simp only [augDecompF_eq_sum]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun c₀ hc₀ ↦ ?_
    rw [augChainMat_eq_sum_augChain k p ω (mem_validMidIntChainsSk.mp hc₀), Finset.sum_map]; rfl
  · intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp h2
    exact hne (congrArg Prod.fst hEq).symm

/-- `chainFactor` is injective on `fullChainItems`. -/
theorem chainFactor_injective_on_full {n d D_V C j : ℕ} {x₁ x₂ : ChainItem n}
    (hx₁ : x₁ ∈ fullChainItems n d D_V C j) (hx₂ : x₂ ∈ fullChainItems n d D_V C j)
    (h1 : x₁.1.1.length = j) (h2 : x₂.1.1.length = j)
    (hEq : ∀ i : Fin (2 * j + 1), chainFactor x₁ h1 i = chainFactor x₂ h2 i) : x₁ = x₂ := by
  have hlist : chainFactorList x₁.1.1 x₁.2 = chainFactorList x₂.1.1 x₂.2 := by
    apply List.ext_getElem
    · rw [chainFactorList_length, chainFactorList_length, h1, h2]
    · intro idx hi1 hi2
      have hlt : idx < 2 * j + 1 := by rw [chainFactorList_length, h1] at hi1; exact hi1
      exact hEq ⟨idx, hlt⟩
  obtain ⟨hps, hU⟩ := chainFactorList_injective hlist
  have hT₁ : x₁.2.toRibbon.midSkeleton = x₁.1.2 :=
    (mem_permMiddleOfMidSet_props (isValidMidIntChainSk_pieces
      (mem_fullChainItems.mp hx₁).1).1 (mem_fullChainItems.mp hx₁).2).2.1
  have hT₂ : x₂.2.toRibbon.midSkeleton = x₂.1.2 :=
    (mem_permMiddleOfMidSet_props (isValidMidIntChainSk_pieces
      (mem_fullChainItems.mp hx₂).1).1 (mem_fullChainItems.mp hx₂).2).2.1
  exact Prod.ext (Prod.ext hps (by rw [← hT₁, ← hT₂, hU])) hU

/-- Composed fields of `augChainOfSk` match aggregates over `chainFactor` on `fullChainItems`. -/
theorem augChainOfSk_fields_eq_chainFactor_full {n d D_V C j : ℕ} {x : ChainItem n}
    (hx : x ∈ fullChainItems n d D_V C j) (hlen : x.1.1.length = j) :
    (augChainOfSk x.1.1 x.2).V = Finset.univ.biUnion (fun i : Fin (2 * j + 1) ↦
        (chainFactor x hlen i).V) ∧
    (augChainOfSk x.1.1 x.2).A = (chainFactor x hlen 0).A ∧
    (augChainOfSk x.1.1 x.2).B = (chainFactor x hlen (Fin.last (2 * j))).B ∧
    (augChainOfSk x.1.1 x.2).E = ∑ i : Fin (2 * j + 1), (chainFactor x hlen i).E ∧
    (augChainOfSk x.1.1 x.2).F_miss = Finset.univ.biUnion (fun i : Fin (2 * j + 1) ↦
        (chainFactor x hlen i).F_miss) ∧
    (augChainOfSk x.1.1 x.2).Q_quasi = ∑ i : Fin (2 * j + 1), (chainFactor x hlen i).Q_quasi := by
  have hcomp := chainFactorList_composable (mem_fullChainItems.mp hx).1 (mem_fullChainItems.mp hx).2
  have haux : ∀ (ps : List (Ribbon n × Ribbon n)) (U : AugRibbon n),
      (augChainOfSk ps U).V = (chainFactorList ps U).foldr (fun R acc ↦ R.V ∪ acc) ∅ ∧
      (augChainOfSk ps U).E = ((chainFactorList ps U).map AugRibbon.E).sum ∧
      (augChainOfSk ps U).F_miss = (chainFactorList ps U).foldr (fun R acc ↦ R.F_miss ∪ acc) ∅ ∧
      (augChainOfSk ps U).Q_quasi = ((chainFactorList ps U).map AugRibbon.Q_quasi).sum := by
    intro ps U; induction ps with
    | nil => simp [augChainOfSk_eq]
    | cons q rest ih =>
      rcases q with ⟨G₀, G'₀⟩
      obtain ⟨hV, hE, hF, hQ⟩ := ih
      have hfold : ∀ {α : Type} [DecidableEq α] (f : AugRibbon n → Finset α)
          (L : List (AugRibbon n)) (R : AugRibbon n),
          (L ++ [R]).foldr (fun X acc ↦ f X ∪ acc) ∅ =
            L.foldr (fun X acc ↦ f X ∪ acc) ∅ ∪ f R := by
        intro α _ f L R; induction L with
        | nil => simp
        | cons a l ihl => simp [ihl, Finset.union_assoc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (augLeftOfMid G₀).V ∪ (augChainOfSk rest U).V ∪ (augLeftOfMid G'₀).V = _
        simp only [chainFactorList_cons, List.cons_append, List.foldr_cons, hfold, hV,
          AugRibbon.transpose_V, Finset.union_assoc]
      · change (augLeftOfMid G₀).E + (augChainOfSk rest U).E + (augLeftOfMid G'₀).E = _
        simp only [chainFactorList_cons, List.cons_append, List.map_cons, List.map_append,
          List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, add_zero, hE,
          AugRibbon.transpose_E, add_assoc]
      · change (augLeftOfMid G₀).F_miss ∪ (augChainOfSk rest U).F_miss ∪
            (augLeftOfMid G'₀).F_miss = _
        simp only [chainFactorList_cons, List.cons_append, List.foldr_cons, hfold, hF,
          AugRibbon.transpose_F_miss, Finset.union_assoc]
      · change (augLeftOfMid G₀).Q_quasi + (augChainOfSk rest U).Q_quasi +
            (augLeftOfMid G'₀).Q_quasi = _
        simp only [chainFactorList_cons, List.cons_append, List.map_cons, List.map_append,
          List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, add_zero, hQ,
          AugRibbon.transpose_Q_quasi, add_assoc]
  obtain ⟨hV, hE, hF, hQ⟩ := haux x.1.1 x.2
  have hfold_biUnion : ∀ {α : Type} [DecidableEq α] (f : AugRibbon n → Finset α)
      (L : List (AugRibbon n)) (m : ℕ) (hm : L.length = m),
      L.foldr (fun R acc ↦ f R ∪ acc) ∅ =
        Finset.univ.biUnion fun i : Fin m ↦ f (L[i.1]'(hm.symm ▸ i.2)) := by
    intro α _ f L m hm; ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    have hmem : ∀ L' : List (AugRibbon n),
        a ∈ L'.foldr (fun R acc ↦ f R ∪ acc) ∅ ↔ ∃ R ∈ L', a ∈ f R := by
      intro L'; induction L' with
      | nil => simp
      | cons r ls ih => simp [Finset.mem_union, ih]
    rw [hmem]
    constructor
    · rintro ⟨R, hR, ha⟩; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hR
      exact ⟨⟨idx, hm ▸ hidx⟩, ha⟩
    · rintro ⟨i, ha⟩; exact ⟨L[i.1]'(hm.symm ▸ i.2), List.getElem_mem _, ha⟩
  have hsum_fin : ∀ {M : Type} [AddCommMonoid M] (f : AugRibbon n → M)
      (L : List (AugRibbon n)) (m : ℕ) (hm : L.length = m),
      (L.map f).sum = ∑ i : Fin m, f (L[i.1]'(hm.symm ▸ i.2)) := by
    intro M _ f L m hm; subst hm; rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem <;> simp
  have hLlen : (chainFactorList x.1.1 x.2).length = 2 * j + 1 := by
    rw [chainFactorList_length, hlen]
  refine ⟨?_, hcomp.1.symm, ?_, ?_, ?_, ?_⟩
  · rw [hV]; exact hfold_biUnion AugRibbon.V _ _ hLlen
  · convert hcomp.2.1.symm using 2; simp only [chainFactor_eq, Fin.val_last]; congr 1; omega
  · rw [hE]; exact hsum_fin AugRibbon.E _ _ hLlen
  · rw [hF]; exact hfold_biUnion AugRibbon.F_miss _ _ hLlen
  · rw [hQ]; exact hsum_fin AugRibbon.Q_quasi _ _ hLlen

/-- `patternOfEmbeds` embedded along `patternOfEmbedsMap` equals `augChainOfSk` on
`fullChainItems`. -/
theorem patternOfEmbeds_embed_eq_augChainOfSk_full {n d D_V C j : ℕ} {x : ChainItem n}
    (hx : x ∈ fullChainItems n d D_V C j) (hlen : x.1.1.length = j)
    (α : Fin (2 * j + 1) → AugShape)
    (φ : ∀ i : Fin (2 * j + 1), Fin (α i).v ↪ Fin n)
    (hφ : ∀ i : Fin (2 * j + 1), (α i).embed (φ i) = chainFactor x hlen i) :
    let hbd : ∀ r : Fin (2 * j), ((α r.castSucc).embed (φ r.castSucc)).B =
        ((α r.succ).embed (φ r.succ)).A := fun r ↦ by
      rw [hφ, hφ]
      exact (chainFactorList_composable (mem_fullChainItems.mp hx).1
        (mem_fullChainItems.mp hx).2).2.2 r.1 (by rw [chainFactorList_length, hlen]; omega)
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
  obtain ⟨hV, hA, hB, hE, hF, hQ⟩ := augChainOfSk_fields_eq_chainFactor_full hx hlen
  apply AugRibbon.ext
  · rw [hV]; ext v
    change v ∈ (Finset.univ : Finset (Fin P.part.parts.card)).map ψ ↔ _
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨b, rfl⟩; obtain ⟨i, u, rfl⟩ := P.exists_augFactorEmbed_eq b
      refine ⟨i, ?_⟩; rw [← hφ i]
      exact Finset.mem_map.mpr ⟨u, Finset.mem_univ _, (patternOfEmbedsMap_comp α φ hbd i u).symm⟩
    · rintro ⟨i, hv⟩; rw [← hφ i] at hv; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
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
    rw [hms Finset.univ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hφ i, Multiset.map_map]
    have hfn : mapNonDiagEdge ψ ∘ mapNonDiagEdge (P.augFactorEmbed i) = mapNonDiagEdge (φ i) := by
      funext e; exact congrArg (fun g : _ ↪ _ ↦ g e) (hcompE i)
    rw [hfn]; rfl
  · rw [hF]; ext e
    change e ∈ (Finset.univ.biUnion fun i : Fin (2 * j + 1) ↦
        (α i).F_miss.map (mapNonDiagEdgeEmb (P.augFactorEmbed i))).map
          (mapNonDiagEdgeEmb ψ) ↔ _
    simp only [Finset.mem_map, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, e₀, he₀, rfl⟩, rfl⟩; refine ⟨i, ?_⟩; rw [← hφ i]
      exact Finset.mem_map.mpr ⟨e₀, he₀, (congrArg (fun g : _ ↪ _ ↦ g e₀) (hcompE i)).symm⟩
    · rintro ⟨i, he⟩; rw [← hφ i] at he; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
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
    rw [hms Finset.univ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hφ i, Multiset.map_map]; refine Multiset.map_congr rfl fun S _ ↦ ?_
    simp only [Function.comp_apply, Finset.map_map, hcompE i]

/-- Helper: any two injections `Fin k ↪ Fin n` are conjugate by a permutation of `Fin n`. -/
private lemma exists_perm_trans_eq_full {k n : ℕ} (φ₀ φ₁ : Fin k ↪ Fin n) :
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

/-- Permutation conjugacy from `PatternEquiv` on `fullChainItems`. -/
theorem chain_perm_conj_of_patternEquiv_full {n d D_V C j : ℕ} {x₁ x₂ : ChainItem n}
    (hx₁ : x₁ ∈ fullChainItems n d D_V C j) (hx₂ : x₂ ∈ fullChainItems n d D_V C j)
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
    rw [← hφ₁ i]; exact ((α i).embed_eq_embed_iff (φ₁' i) (φ₁ i)).mpr ⟨g i, rfl⟩
  have hbd₁' : ∀ r : Fin (2 * j), ((α r.castSucc).embed (φ₁' r.castSucc)).B =
      ((α r.succ).embed (φ₁' r.succ)).A := fun r ↦ by
    rw [hφ₁', hφ₁', ← hφ₁, ← hφ₁]; exact hbd₁ r
  have hPeq : patternOfEmbeds α φ₁' hbd₁' = patternOfEmbeds α φ₂ hbd₂ := by
    rw [← hg]
    have hpart_iff : ∀ {φ : ∀ i : Fin (2 * j + 1), Fin (α i).v ↪ Fin n}
        (hbd : ∀ r : Fin (2 * j), ((α r.castSucc).embed (φ r.castSucc)).B =
          ((α r.succ).embed (φ r.succ)).A)
        (i₁ i₂ : Fin (2 * j + 1)) (u₁ : Fin (α i₁).v) (u₂ : Fin (α i₂).v),
        (patternOfEmbeds α φ hbd).part.part ⟨i₁, u₁⟩ =
          (patternOfEmbeds α φ hbd).part.part ⟨i₂, u₂⟩ ↔ φ i₁ u₁ = φ i₂ u₂ :=
      fun {φ} hbd i₁ i₂ u₁ u₂ ↦ by
        have h1 : (patternOfEmbeds α φ hbd).part.part ⟨i₁, u₁⟩ =
            (patternOfEmbeds α φ hbd).part.part ⟨i₂, u₂⟩ ↔
            (patternOfEmbeds α φ hbd).augFactorEmbed i₁ u₁ =
              (patternOfEmbeds α φ hbd).augFactorEmbed i₂ u₂ := by
          simp only [AugIntersectionPattern.augFactorEmbed_apply, EmbeddingLike.apply_eq_iff_eq,
            Subtype.ext_iff]
        rw [h1]
        constructor
        · intro h
          have h' := congrArg (patternOfEmbedsMap α φ hbd) h
          simpa only [patternOfEmbedsMap_comp] using h'
        · intro h
          exact (patternOfEmbedsMap α φ hbd).injective
            (by simpa only [patternOfEmbedsMap_comp] using h)
    have hker : ∀ z₁ z₂ : VertSum (fun i ↦ (α i).toShape),
        (patternOfEmbeds α φ₁' hbd₁').part.part z₁ = (patternOfEmbeds α φ₁' hbd₁').part.part z₂ ↔
        (AugIntersectionPattern.actPattern g (patternOfEmbeds α φ₁ hbd₁)).part.part z₁ =
          (AugIntersectionPattern.actPattern g (patternOfEmbeds α φ₁ hbd₁)).part.part z₂ := by
      rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
      rw [AugIntersectionPattern.actPattern_part_eq_iff]
      change (patternOfEmbeds α φ₁' hbd₁').part.part ⟨i₁, u₁⟩ =
          (patternOfEmbeds α φ₁' hbd₁').part.part ⟨i₂, u₂⟩ ↔
        (patternOfEmbeds α φ₁ hbd₁).part.part ⟨i₁, (g i₁).1 u₁⟩ =
          (patternOfEmbeds α φ₁ hbd₁).part.part ⟨i₂, (g i₂).1 u₂⟩
      rw [hpart_iff hbd₁' i₁ i₂ u₁ u₂, hpart_iff hbd₁ i₁ i₂ ((g i₁).1 u₁) ((g i₂).1 u₂)]
      rfl
    ext1; apply Finpartition.ext; ext B
    have hpeq : ∀ z, (patternOfEmbeds α φ₁' hbd₁').part.part z =
        (AugIntersectionPattern.actPattern g (patternOfEmbeds α φ₁ hbd₁)).part.part z := fun z ↦ by
      ext y
      rw [(patternOfEmbeds α φ₁' hbd₁').part.mem_part_iff_part_eq_part
            (Finset.mem_univ y) (Finset.mem_univ z),
          (AugIntersectionPattern.actPattern g
            (patternOfEmbeds α φ₁ hbd₁)).part.mem_part_iff_part_eq_part
            (Finset.mem_univ y) (Finset.mem_univ z)]
      exact hker y z
    constructor <;> intro hB
    · obtain ⟨z, _, rfl⟩ := (patternOfEmbeds α φ₁' hbd₁').part.part_surjOn hB
      rw [hpeq z]
      exact (AugIntersectionPattern.actPattern g _).part.part_mem.mpr (Finset.mem_univ z)
    · obtain ⟨z, _, rfl⟩ := (AugIntersectionPattern.actPattern g _).part.part_surjOn hB
      rw [← hpeq z]; exact (patternOfEmbeds α φ₁' hbd₁').part.part_mem.mpr (Finset.mem_univ z)
  let ψ₁ : Fin (patternOfEmbeds α φ₂ hbd₂).toAugShape.v ↪ Fin n :=
    (Fin.castOrderIso (congrArg (fun P ↦ P.toAugShape.v) hPeq.symm)).toEquiv.toEmbedding.trans
      (patternOfEmbedsMap α φ₁' hbd₁')
  let ψ₂ := patternOfEmbedsMap α φ₂ hbd₂
  obtain ⟨σ, hσ⟩ := exists_perm_trans_eq_full ψ₁ ψ₂
  refine ⟨σ, chainFactor_injective_on_full ((mem_fullChainItems_mapPerm σ x₁).mpr hx₁) hx₂
    (by simp [ChainItem.mapPerm_eq, h1]) h2 fun i ↦ ?_⟩
  rw [chainFactor_mapPerm (hlen := h1), ← hφ₁' i, ← hφ₂ i, AugShape.embed_mapPerm]
  congr 1; apply Function.Embedding.ext; intro u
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
  rw [h1', h2'] at h3'; exact h3'

/-! ### Unconditioned Equivariant Orbit-Tuple & Pattern Collapse -/

/-- Factor-orbit tuple of a chain item `x` for unconditioned collapse. -/
noncomputable def fullOrbitTuple (j : ℕ) {n : ℕ} (x : ChainItem n) :
    Fin (2 * j + 1) → Finset (AugRibbon n) := fun i ↦
  if hlen : x.1.1.length = j then
    (AugShape.ofRibbon (chainFactor x hlen i)).ribbons n
  else ∅

/-- `fullOrbitTuple` is `Equiv.Perm (Fin n)`-invariant. -/
theorem fullOrbitTuple_mapPerm {n j : ℕ} (σ : Equiv.Perm (Fin n)) (x : ChainItem n) :
    fullOrbitTuple j (x.mapPerm σ) = fullOrbitTuple j x := by
  funext i
  have hlen_iff : (x.mapPerm σ).1.1.length = j ↔ x.1.1.length = j := by simp [ChainItem.mapPerm_eq]
  unfold fullOrbitTuple
  by_cases h : x.1.1.length = j
  · rw [dite_eq_left (hlen_iff.mpr h), dite_eq_left h, chainFactor_mapPerm]
    exact ((AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, rfl⟩).symm
  · rw [dite_eq_right (fun h' ↦ h (hlen_iff.mp h')), dite_eq_right h]

/-- Evaluation of `fullOrbitTuple` when `x.1.1.length = j`. -/
theorem fullOrbitTuple_apply_of_length {n j : ℕ} {x : ChainItem n} (hlen : x.1.1.length = j)
    (i : Fin (2 * j + 1)) :
    fullOrbitTuple j x i = (AugShape.ofRibbon (chainFactor x hlen i)).ribbons n := by
  unfold fullOrbitTuple; rw [dite_eq_left hlen]

/-- Factor-orbit tuples occurring in `fullChainItems n d D_V C j`. -/
noncomputable def fullFactorOrbits (n d D_V C j : ℕ) :
    Finset (Fin (2 * j + 1) → Finset (AugRibbon n)) := by
  classical
  exact (fullChainItems n d D_V C j).image (fullOrbitTuple j)

/-- Nonemptiness of each coordinate orbit `O i` for `O ∈ fullFactorOrbits`. -/
theorem fullFactorOrbits_coord_nonempty {n d D_V C j : ℕ}
    {O : Fin (2 * j + 1) → Finset (AugRibbon n)} (hO : O ∈ fullFactorOrbits n d D_V C j)
    (i : Fin (2 * j + 1)) : (O i).Nonempty := by
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
  have hlen := isValidMidIntChainSk_length (mem_fullChainItems.mp hx).1
  refine ⟨chainFactor x hlen i, ?_⟩
  unfold fullOrbitTuple; rw [dite_eq_left hlen]; exact AugShape.mem_ofRibbon_ribbons _

/-- Canonical factor shape `α_O i` for `O ∈ fullFactorOrbits`. -/
noncomputable def fullFactorShape {n d D_V C j : ℕ}
    (O : {O // O ∈ fullFactorOrbits n d D_V C j}) (i : Fin (2 * j + 1)) : AugShape :=
  AugShape.ofRibbon (AugShape.orbitRep (O.1 i) (fullFactorOrbits_coord_nonempty O.2 i))

/-- `(fullFactorShape O i).ribbons n = O.1 i`. -/
theorem fullFactorShape_ribbons {n d D_V C j : ℕ}
    (O : {O // O ∈ fullFactorOrbits n d D_V C j}) (i : Fin (2 * j + 1)) :
    (fullFactorShape O i).ribbons n = O.1 i := by
  classical
  obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp O.2
  have hlen := isValidMidIntChainSk_length (mem_fullChainItems.mp hx).1
  have hOi : O.1 i = (AugShape.ofRibbon (chainFactor x hlen i)).ribbons n := by
    rw [← hEq]; unfold fullOrbitTuple; rw [dite_eq_left hlen]
  set R₁ := chainFactor x hlen i
  set R₀ := AugShape.orbitRep (O.1 i) (fullFactorOrbits_coord_nonempty O.2 i)
  have hR₀in : R₀ ∈ (AugShape.ofRibbon R₁).ribbons n :=
    hOi ▸ AugShape.orbitRep_mem (fullFactorOrbits_coord_nonempty O.2 i)
  rw [AugShape.ribbons_eq_perm_orbit _ (AugShape.canonEmbed R₁), AugShape.ofRibbon_embed] at hR₀in
  obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hR₀in
  exact ((AugShape.ofRibbon_ribbons_eq_iff R₁ R₀).mpr ⟨σ, hσ⟩).symm.trans hOi.symm

/-- `Equiv.Perm (Fin n)`-orbits of `fullChainItems` in the fiber of `O`. -/
noncomputable def fullPermOrbits {n d D_V C j : ℕ}
    (O : {O // O ∈ fullFactorOrbits n d D_V C j}) : Finset (Finset (ChainItem n)) := by
  classical
  exact ((fullChainItems n d D_V C j).filter fun x ↦ fullOrbitTuple j x = O.1).image
    fun x ↦ Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ x.mapPerm σ

/-- Nonemptiness of each `orb ∈ fullPermOrbits O`. -/
theorem fullPermOrbits_nonempty {n d D_V C j : ℕ}
    {O : {O // O ∈ fullFactorOrbits n d D_V C j}}
    {orb : Finset (ChainItem n)} (horb : orb ∈ fullPermOrbits O) : orb.Nonempty := by
  classical
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp horb
  exact ⟨x, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ChainItem.mapPerm_one x⟩⟩

/-- Canonical representative of `orb ∈ fullPermOrbits O`. -/
noncomputable def fullPermOrbitRep {n d D_V C j : ℕ}
    {O : {O // O ∈ fullFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ fullPermOrbits O}) : ChainItem n :=
  Classical.choose (fullPermOrbits_nonempty orb.2)

/-- Properties of `fullPermOrbitRep orb`. -/
theorem fullPermOrbitRep_props {n d D_V C j : ℕ}
    {O : {O // O ∈ fullFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ fullPermOrbits O}) :
    fullPermOrbitRep orb ∈ orb.1 ∧
    fullPermOrbitRep orb ∈ fullChainItems n d D_V C j ∧
    fullOrbitTuple j (fullPermOrbitRep orb) = O.1 ∧
    ∀ y : ChainItem n, y ∈ orb.1 ↔
      ∃ σ : Equiv.Perm (Fin n), (fullPermOrbitRep orb).mapPerm σ = y := by
  classical
  have hmem : fullPermOrbitRep orb ∈ orb.1 := Classical.choose_spec (fullPermOrbits_nonempty orb.2)
  obtain ⟨x₀, hx₀f, hEq⟩ := Finset.mem_image.mp orb.2
  obtain ⟨hx₀v, hx₀O⟩ := Finset.mem_filter.mp hx₀f
  have hin : fullPermOrbitRep orb ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ x₀.mapPerm σ) :=
    hEq ▸ hmem
  obtain ⟨τ, _, hτ⟩ := Finset.mem_image.mp hin
  refine ⟨hmem, hτ ▸ (mem_fullChainItems_mapPerm τ x₀).mpr hx₀v,
    hτ ▸ (fullOrbitTuple_mapPerm τ x₀).trans hx₀O, ?_⟩
  intro y; rw [← hEq]; simp only [Finset.mem_image, Finset.mem_univ, true_and, ← hτ]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ * τ⁻¹, by rw [← ChainItem.mapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  · rintro ⟨σ, rfl⟩; exact ⟨σ * τ, by rw [ChainItem.mapPerm_mul]⟩

private lemma exists_fullFactorEmbeds {n d D_V C j : ℕ}
    {O : {O // O ∈ fullFactorOrbits n d D_V C j}} {x : ChainItem n}
    (hlen : x.1.1.length = j) (hO : fullOrbitTuple j x = O.1) (i : Fin (2 * j + 1)) :
    ∃ φ : Fin (fullFactorShape O i).v ↪ Fin n,
      (fullFactorShape O i).embed φ = chainFactor x hlen i := by
  classical
  have hmem : chainFactor x hlen i ∈ (fullFactorShape O i).ribbons n := by
    rw [fullFactorShape_ribbons O i, ← hO]
    unfold fullOrbitTuple; rw [dite_eq_left hlen]; exact AugShape.mem_ofRibbon_ribbons _
  obtain ⟨φ, _, hφ⟩ := Finset.mem_image.mp hmem; exact ⟨φ, hφ⟩

/-- Chosen factor embeddings for `fullPermOrbitRep orb`. -/
noncomputable def fullPermOrbitFactorEmbeds {n d D_V C j : ℕ}
    {O : {O // O ∈ fullFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ fullPermOrbits O}) (i : Fin (2 * j + 1)) :
    Fin (fullFactorShape O i).v ↪ Fin n :=
  Classical.choose (exists_fullFactorEmbeds
    (isValidMidIntChainSk_length (mem_fullChainItems.mp (fullPermOrbitRep_props orb).2.1).1)
    (fullPermOrbitRep_props orb).2.2.1 i)

/-- Specification of `fullPermOrbitFactorEmbeds`. -/
theorem fullPermOrbitFactorEmbeds_spec {n d D_V C j : ℕ}
    {O : {O // O ∈ fullFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ fullPermOrbits O}) (i : Fin (2 * j + 1)) :
    (fullFactorShape O i).embed (fullPermOrbitFactorEmbeds orb i) =
      chainFactor (fullPermOrbitRep orb)
        (isValidMidIntChainSk_length
          (mem_fullChainItems.mp (fullPermOrbitRep_props orb).2.1).1) i :=
  Classical.choose_spec (exists_fullFactorEmbeds
    (isValidMidIntChainSk_length (mem_fullChainItems.mp (fullPermOrbitRep_props orb).2.1).1)
    (fullPermOrbitRep_props orb).2.2.1 i)

/-- Canonical induced `AugIntersectionPattern` of `orb ∈ fullPermOrbits O`. -/
noncomputable def fullPermOrbitPattern {n d D_V C j : ℕ}
    {O : {O // O ∈ fullFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ fullPermOrbits O}) :
    AugIntersectionPattern (fullFactorShape O) :=
  patternOfEmbeds (fullFactorShape O) (fullPermOrbitFactorEmbeds orb) (fun r ↦ by
    rw [fullPermOrbitFactorEmbeds_spec, fullPermOrbitFactorEmbeds_spec]
    have hx := (fullPermOrbitRep_props orb).2.1
    have hlen := isValidMidIntChainSk_length (mem_fullChainItems.mp hx).1
    exact (chainFactorList_composable (mem_fullChainItems.mp hx).1
      (mem_fullChainItems.mp hx).2).2.2 r.1 (by rw [chainFactorList_length, hlen]; omega))

/-- Canonical embedding of `(fullPermOrbitPattern orb).toAugShape`. -/
noncomputable def fullPermOrbitEmbed {n d D_V C j : ℕ}
    {O : {O // O ∈ fullFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ fullPermOrbits O}) :
    Fin (fullPermOrbitPattern orb).toAugShape.v ↪ Fin n :=
  patternOfEmbedsMap (fullFactorShape O) (fullPermOrbitFactorEmbeds orb) (fun r ↦ by
    rw [fullPermOrbitFactorEmbeds_spec, fullPermOrbitFactorEmbeds_spec]
    have hx := (fullPermOrbitRep_props orb).2.1
    have hlen := isValidMidIntChainSk_length (mem_fullChainItems.mp hx).1
    exact (chainFactorList_composable (mem_fullChainItems.mp hx).1
      (mem_fullChainItems.mp hx).2).2.2 r.1 (by rw [chainFactorList_length, hlen]; omega))

/-- Specification of `fullPermOrbitEmbed`. -/
theorem fullPermOrbitEmbed_spec {n d D_V C j : ℕ}
    {O : {O // O ∈ fullFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ fullPermOrbits O}) :
    (fullPermOrbitPattern orb).toAugShape.embed (fullPermOrbitEmbed orb) =
      augChainOfSk (fullPermOrbitRep orb).1.1 (fullPermOrbitRep orb).2 :=
  patternOfEmbeds_embed_eq_augChainOfSk_full (fullPermOrbitRep_props orb).2.1
    (isValidMidIntChainSk_length (mem_fullChainItems.mp (fullPermOrbitRep_props orb).2.1).1)
    (fullFactorShape O) (fullPermOrbitFactorEmbeds orb) (fullPermOrbitFactorEmbeds_spec orb)

/-- Fiber multiplicity of `orb ∈ fullPermOrbits O`. -/
noncomputable def fullPermOrbitMult {n d D_V C j : ℕ}
    {O : {O // O ∈ fullFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ fullPermOrbits O}) : ℕ := by
  classical
  exact (orb.1.filter fun x ↦
    augChainOfSk x.1.1 x.2 =
      augChainOfSk (fullPermOrbitRep orb).1.1 (fullPermOrbitRep orb).2).card

/-- Distinct orbits in `fullPermOrbits O` yield non-`PatternEquiv` patterns. -/
theorem fullPermOrbits_patterns_nonequiv {n d D_V C j : ℕ}
    {O : {O // O ∈ fullFactorOrbits n d D_V C j}}
    {orb₁ orb₂ : {orb // orb ∈ fullPermOrbits O}}
    (heq : AugIntersectionPattern.PatternEquiv (fullPermOrbitPattern orb₁)
      (fullPermOrbitPattern orb₂)) : orb₁ = orb₂ := by
  obtain ⟨σ, hσ⟩ := chain_perm_conj_of_patternEquiv_full
    (fullPermOrbitRep_props orb₁).2.1 (fullPermOrbitRep_props orb₂).2.1
    (isValidMidIntChainSk_length (mem_fullChainItems.mp (fullPermOrbitRep_props orb₁).2.1).1)
    (isValidMidIntChainSk_length (mem_fullChainItems.mp (fullPermOrbitRep_props orb₂).2.1).1)
    (fullFactorShape O) (fullPermOrbitFactorEmbeds orb₁) (fullPermOrbitFactorEmbeds orb₂)
    (fullPermOrbitFactorEmbeds_spec orb₁) (fullPermOrbitFactorEmbeds_spec orb₂) _ _ heq
  apply Subtype.ext; change orb₁.1 = orb₂.1; ext y
  rw [(fullPermOrbitRep_props orb₁).2.2.2 y, (fullPermOrbitRep_props orb₂).2.2.2 y, ← hσ]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ * σ⁻¹, by rw [← ChainItem.mapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  · rintro ⟨τ, rfl⟩; exact ⟨τ * σ, by rw [ChainItem.mapPerm_mul]⟩

/-- Multiplicity bound: `fullPermOrbitMult orb ≤ numDecomp (fullPermOrbitPattern orb)`. -/
theorem fullPermOrbitMult_le_numDecomp {n d D_V C j : ℕ}
    {O : {O // O ∈ fullFactorOrbits n d D_V C j}}
    (orb : {orb // orb ∈ fullPermOrbits O}) :
    fullPermOrbitMult orb ≤ AugIntersectionPattern.numDecomp (fullPermOrbitPattern orb) := by
  classical
  set x₀ := fullPermOrbitRep orb
  set P := fullPermOrbitPattern orb
  set ψ₀ := fullPermOrbitEmbed orb
  set φ₀ := fullPermOrbitFactorEmbeds orb
  set H := AugIntersectionPattern.decompStabilizer P
  have hx₀v := (fullPermOrbitRep_props orb).2.1
  have hlen₀ := isValidMidIntChainSk_length (mem_fullChainItems.mp hx₀v).1
  have hψ₀ : P.toAugShape.embed ψ₀ = augChainOfSk x₀.1.1 x₀.2 := fullPermOrbitEmbed_spec orb
  let fib := orb.1.filter fun x ↦ augChainOfSk x.1.1 x.2 = augChainOfSk x₀.1.1 x₀.2
  have hex_aut : ∀ x : fib, ∃ σ : Equiv.Perm (Fin n),
      x₀.mapPerm σ = x.1 ∧
      ∃ τ : P.toAugShape.autGroup, τ.1.toEmbedding.trans ψ₀ = ψ₀.trans σ.toEmbedding := by
    intro ⟨x, hx⟩
    obtain ⟨hxorb, hxM⟩ := Finset.mem_filter.mp hx
    obtain ⟨σ, hσ⟩ := ((fullPermOrbitRep_props orb).2.2.2 x).mp hxorb
    have hemb : P.toAugShape.embed (ψ₀.trans σ.toEmbedding) = P.toAugShape.embed ψ₀ := by
      rw [← AugShape.embed_mapPerm, hψ₀, ← augChainOfSk_mapPerm]
      have : augChainOfSk (x₀.mapPerm σ).1.1 (x₀.mapPerm σ).2 = augChainOfSk x.1.1 x.2 := by rw [hσ]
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
    have hmemH : (τOf x₁)⁻¹ * τOf x₂ ∈ H := QuotientGroup.eq.mp hEq
    apply Subtype.ext
    have hx₁v : x₁.1 ∈ fullChainItems n d D_V C j :=
      hσ₁ ▸ (mem_fullChainItems_mapPerm σ₁ x₀).mpr hx₀v
    have hx₂v : x₂.1 ∈ fullChainItems n d D_V C j :=
      hσ₂ ▸ (mem_fullChainItems_mapPerm σ₂ x₀).mpr hx₀v
    have hl1 := isValidMidIntChainSk_length (mem_fullChainItems.mp hx₁v).1
    have hl2 := isValidMidIntChainSk_length (mem_fullChainItems.mp hx₂v).1
    refine chainFactor_injective_on_full hx₁v hx₂v hl1 hl2 fun i ↦ ?_
    obtain ⟨g, hg⟩ := (AugIntersectionPattern.mem_decompStabilizer.mp hmemH) i
    have hfactor : ∀ (x : ChainItem n) (σ : Equiv.Perm (Fin n)) (hx : x₀.mapPerm σ = x)
        (hl : x.1.1.length = j),
        chainFactor x hl i = (fullFactorShape O i).embed ((φ₀ i).trans σ.toEmbedding) := by
      intro x σ hx hl; subst hx
      rw [chainFactor_mapPerm σ x₀ hlen₀ i, ← fullPermOrbitFactorEmbeds_spec orb i,
        AugShape.embed_mapPerm]
    rw [hfactor x₁.1 σ₁ hσ₁ hl1, hfactor x₂.1 σ₂ hσ₂ hl2]
    refine ((fullFactorShape O i).embed_eq_embed_iff _ _).mpr ⟨g⁻¹, ?_⟩
    ext u
    have hcomp_i : ∀ u' : Fin (fullFactorShape O i).v,
        ψ₀ (P.augFactorEmbed i u') = φ₀ i u' := fun u' ↦ patternOfEmbedsMap_comp ..
    have h1 : σ₁ (φ₀ i u) = ψ₀ ((τOf x₁).1 (P.augFactorEmbed i u)) := by
      have h := congrArg (fun e : _ ↪ _ ↦ e (P.augFactorEmbed i u)) hτ₁
      change ψ₀ ((τOf x₁).1 (P.augFactorEmbed i u)) = σ₁ (ψ₀ (P.augFactorEmbed i u)) at h
      rw [hcomp_i] at h; exact h.symm
    have h2 : σ₂ (φ₀ i (g⁻¹.1 u)) = ψ₀ ((τOf x₂).1 (P.augFactorEmbed i (g⁻¹.1 u))) := by
      have h := congrArg (fun e : _ ↪ _ ↦ e (P.augFactorEmbed i (g⁻¹.1 u))) hτ₂
      change ψ₀ ((τOf x₂).1 (P.augFactorEmbed i (g⁻¹.1 u))) =
        σ₂ (ψ₀ (P.augFactorEmbed i (g⁻¹.1 u))) at h
      rw [hcomp_i] at h; exact h.symm
    have hg' : ((τOf x₁)⁻¹ * τOf x₂).1 (P.augFactorEmbed i (g⁻¹.1 u)) = P.augFactorEmbed i u := by
      rw [hg (g⁻¹.1 u)]
      have : g.1 (g⁻¹.1 u) = u := by change (g * g⁻¹).1 u = u; rw [mul_inv_cancel]; rfl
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
  rw [AugIntersectionPattern.numDecomp_eq_index]; exact hcard.trans hind.le

/-- Equivariant collapse of a `fullOrbitTuple`-invariant filtered sum over
`validMidIntChainsSk`. -/
theorem sum_validMidIntChainsSk_filter_eq_sum_patterns {n d D_V C j : ℕ} (k p : ℝ)
    (ω : NonDiagEdge n → Bool)
    (P_sk : List (Ribbon n × Ribbon n) × Ribbon n → Prop)
    (hP_inv : ∀ x₁ ∈ fullChainItems n d D_V C j, ∀ x₂ ∈ fullChainItems n d D_V C j,
      fullOrbitTuple j x₁ = fullOrbitTuple j x₂ → (P_sk x₁.1 ↔ P_sk x₂.1)) :
    ∑ c₀ ∈ @Finset.filter _ P_sk (Classical.decPred _) (validMidIntChainsSk n d D_V C j),
        augChainMat n d k p ω c₀.1 c₀.2 =
      ∑ O ∈ @Finset.filter _
          (fun O ↦ ∃ x ∈ fullChainItems n d D_V C j, fullOrbitTuple j x = O.1 ∧ P_sk x.1)
          (Classical.decPred _) (fullFactorOrbits n d D_V C j).attach,
        ∑ orb ∈ (fullPermOrbits O).attach,
          let x₀ := fullPermOrbitRep orb
          let Pat := fullPermOrbitPattern orb
          (((fullPermOrbitMult orb : ℝ) * chainStdWeight k p x₀.1.1 x₀.2) /
            (Fintype.card Pat.toAugShape.autGroup : ℝ)) •
            Pat.toAugShape.subGraphMatrix n d p ω := by
  classical
  let subItems := (fullChainItems n d D_V C j).filter fun x ↦ P_sk x.1
  have hLHS : ∑ c₀ ∈ (validMidIntChainsSk n d D_V C j).filter P_sk,
    augChainMat n d k p ω c₀.1 c₀.2 =
      ∑ x ∈ subItems, chainStdWeight k p x.1.1 x.2 • (augChainOfSk x.1.1 x.2).subMatrix d p ω := by
    have hbiU : subItems = ((validMidIntChainsSk n d D_V C j).filter P_sk).biUnion fun c₀ ↦
        (permMiddleOfMidSet c₀.2).map ⟨fun U ↦ (c₀, U), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
      ext ⟨c₀, U⟩
      simp only [subItems, fullChainItems, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨c₁, hc₁, U₁, hU₁, hEq⟩, hP⟩; cases hEq; exact ⟨c₀, ⟨hc₁, hP⟩, U, hU₁, rfl⟩
      · rintro ⟨c₁, ⟨hc₁, hP⟩, U₁, hU₁, hEq⟩; cases hEq; exact ⟨⟨c₀, hc₁, U, hU₁, rfl⟩, hP⟩
    rw [hbiU, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun c₀ hc₀ ↦ ?_
      rw [augChainMat_eq_sum_augChain k p ω
          (mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hc₀).1), Finset.sum_map]
      rfl
    · intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp h2
      exact hne (congrArg Prod.fst hEq).symm
  rw [hLHS]
  let subOrbs := (fullFactorOrbits n d D_V C j).filter fun O ↦
    ∃ x ∈ fullChainItems n d D_V C j, fullOrbitTuple j x = O ∧ P_sk x.1
  have hfib1 := Finset.sum_fiberwise_of_maps_to (s := subItems) (t := subOrbs)
    (g := fullOrbitTuple j) (fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1,
        x, (Finset.mem_filter.mp hx).1, rfl, (Finset.mem_filter.mp hx).2⟩)
    (fun x ↦ chainStdWeight k p x.1.1 x.2 • (augChainOfSk x.1.1 x.2).subMatrix d p ω)
  rw [← hfib1, ← Finset.sum_attach subOrbs]
  refine Finset.sum_bij (fun O _ ↦ ⟨O.1, (Finset.mem_filter.mp O.2).1⟩)
    (fun O _ ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp O.2).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : {O // O ∈ fullFactorOrbits n d D_V C j} → _) h))
    (fun O hO ↦ ⟨⟨O.1, Finset.mem_filter.mpr
      ⟨O.2, ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hO).2⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩)
    fun O _ ↦ ?_
  set O' : {O // O ∈ fullFactorOrbits n d D_V C j} := ⟨O.1, (Finset.mem_filter.mp O.2).1⟩
  have hfiltO : subItems.filter (fun x ↦ fullOrbitTuple j x = O'.1) =
      (fullChainItems n d D_V C j).filter fun x ↦ fullOrbitTuple j x = O'.1 := by
    ext x; simp only [subItems, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, hO⟩; exact ⟨hx, hO⟩
    · rintro ⟨hx, hO⟩
      obtain ⟨x_ref, hx_ref, hO_ref, hP_ref⟩ := (Finset.mem_filter.mp O.2).2
      exact ⟨⟨hx, (hP_inv x hx x_ref hx_ref (hO.trans hO_ref.symm)).mpr hP_ref⟩, hO⟩
  rw [hfiltO]
  let 𝒞_O := (fullChainItems n d D_V C j).filter fun x ↦ fullOrbitTuple j x = O'.1
  let orbOf : ChainItem n → Finset (ChainItem n) := fun x ↦
    Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ x.mapPerm σ
  have hfib2 := Finset.sum_fiberwise_of_maps_to (s := 𝒞_O) (t := fullPermOrbits O') (g := orbOf)
    (fun x hx ↦ Finset.mem_image_of_mem _ hx)
    (fun x ↦ chainStdWeight k p x.1.1 x.2 • (augChainOfSk x.1.1 x.2).subMatrix d p ω)
  rw [← hfib2, ← Finset.sum_attach (fullPermOrbits O')]
  refine Finset.sum_congr rfl fun orb _ ↦ ?_
  set x₀ := fullPermOrbitRep orb
  set Pat := fullPermOrbitPattern orb
  set ψ₀ := fullPermOrbitEmbed orb
  have hψ₀ : Pat.toAugShape.embed ψ₀ = augChainOfSk x₀.1.1 x₀.2 := fullPermOrbitEmbed_spec orb
  have hx₀p := fullPermOrbitRep_props orb
  have hfilt : 𝒞_O.filter (fun x ↦ orbOf x = orb.1) = orb.1 := by
    ext x; simp only [Finset.mem_filter, 𝒞_O]
    constructor
    · rintro ⟨_, hEq⟩; rw [← hEq]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ChainItem.mapPerm_one x⟩
    · intro hx; obtain ⟨σ, rfl⟩ := (hx₀p.2.2.2 x).mp hx
      refine ⟨⟨(mem_fullChainItems_mapPerm σ x₀).mpr hx₀p.2.1,
        (fullOrbitTuple_mapPerm σ x₀).trans hx₀p.2.2.1⟩, ?_⟩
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
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hM_term : ∀ M ∈ Pat.toAugShape.ribbons n,
      ∑ x ∈ orb.1.filter (fun x ↦ augChainOfSk x.1.1 x.2 = M),
        chainStdWeight k p x.1.1 x.2 • (augChainOfSk x.1.1 x.2).subMatrix d p ω =
      ((fullPermOrbitMult orb : ℝ) * chainStdWeight k p x₀.1.1 x₀.2) • M.subMatrix d p ω := by
    intro M hM
    have hconst : ∀ x ∈ orb.1.filter (fun x ↦ augChainOfSk x.1.1 x.2 = M),
        chainStdWeight k p x.1.1 x.2 • (augChainOfSk x.1.1 x.2).subMatrix d p ω =
        chainStdWeight k p x₀.1.1 x₀.2 • M.subMatrix d p ω := fun x hx ↦ by
      obtain ⟨hxorb, hxM⟩ := Finset.mem_filter.mp hx
      obtain ⟨σ, rfl⟩ := (hx₀p.2.2.2 x).mp hxorb
      rw [hxM]; exact congrArg (· • _) (chainStdWeight_mapPerm σ k p x₀.1.1 x₀.2)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 2
    rw [AugShape.ribbons_eq_perm_orbit Pat.toAugShape ψ₀, hψ₀] at hM
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hM
    have hcard : (orb.1.filter fun x ↦
        augChainOfSk x.1.1 x.2 = (augChainOfSk x₀.1.1 x₀.2).mapPerm σ).card =
        fullPermOrbitMult orb := by
      unfold fullPermOrbitMult
      refine Finset.card_bij (fun x _ ↦ x.mapPerm σ⁻¹) ?_ ?_ ?_
      · intro x hx; obtain ⟨hxorb, hxM⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · obtain ⟨τ, rfl⟩ := (hx₀p.2.2.2 x).mp hxorb
          exact (hx₀p.2.2.2 _).mpr ⟨σ⁻¹ * τ, ChainItem.mapPerm_mul ..⟩
        · dsimp only [ChainItem.mapPerm_eq]
          rw [augChainOfSk_mapPerm, hxM, ← AugRibbon.mapPerm_mul, inv_mul_cancel,
            AugRibbon.mapPerm_one]
      · intro x₁ _ x₂ _ hEq; exact ChainItem.mapPerm_injective σ⁻¹ hEq
      · intro y hy; obtain ⟨hyorb, hyM⟩ := Finset.mem_filter.mp hy
        refine ⟨y.mapPerm σ, Finset.mem_filter.mpr ⟨?_, ?_⟩,
          by rw [← ChainItem.mapPerm_mul, inv_mul_cancel, ChainItem.mapPerm_one]⟩
        · obtain ⟨τ, rfl⟩ := (hx₀p.2.2.2 y).mp hyorb
          exact (hx₀p.2.2.2 _).mpr ⟨σ * τ, ChainItem.mapPerm_mul ..⟩
        · dsimp only [ChainItem.mapPerm_eq]; rw [augChainOfSk_mapPerm, hyM]
    exact congrArg (Nat.cast (R := ℝ)) hcard
  rw [Finset.sum_congr rfl hM_term, ← Finset.smul_sum]
  have haut_ne : (Fintype.card Pat.toAugShape.autGroup : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  dsimp only
  rw [Pat.toAugShape.subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, smul_smul,
    div_mul_cancel₀ _ haut_ne]

/-- Unconditioned collapse of `augDecompF n d D_V C j k p ω` into intersection patterns. -/
theorem augDecompF_eq_sum_patterns (n d D_V C j : ℕ) (k p : ℝ) (ω : NonDiagEdge n → Bool) :
    augDecompF n d D_V C j k p ω =
      ∑ O ∈ (fullFactorOrbits n d D_V C j).attach,
        ∑ orb ∈ (fullPermOrbits O).attach,
          let x₀ := fullPermOrbitRep orb
          let Pat := fullPermOrbitPattern orb
          (((fullPermOrbitMult orb : ℝ) * chainStdWeight k p x₀.1.1 x₀.2) /
            (Fintype.card Pat.toAugShape.autGroup : ℝ)) •
            Pat.toAugShape.subGraphMatrix n d p ω := by
  classical
  have h1 := sum_validMidIntChainsSk_filter_eq_sum_patterns (n := n) (d := d) (D_V := D_V)
    (C := C) (j := j) k p ω (fun _ ↦ True) (fun _ _ _ _ _ ↦ Iff.rfl)
  simp only [augDecompF_eq_sum]
  refine (Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl).trans (h1.trans ?_)
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext O; simp only [Finset.mem_filter, Finset.mem_attach, true_and, and_true, iff_true]
  obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp O.2; exact ⟨x, hx, hEq⟩

/-! ### Factor-Shape Properties, `densePatDenom`, Edge Bound, and Active-Linearization Transport -/

/-- Structural properties of `fullFactorShape O` (no sparsity hypothesis needed). -/
theorem fullFactorShape_props {n d D_V C j : ℕ}
    (O : {O // O ∈ fullFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ fullPermOrbits O}) :
    let α := fullFactorShape O
    let x₀ := fullPermOrbitRep orb
    (∀ i : Fin (2 * j + 1), (α i).IsPermissibleShape d ∧ (α i).HasPermissibleIndicators ∧
      (α i).v ≤ D_V) ∧
    (∀ r : Fin (2 * j), (α r.castSucc).V.card = (α r.succ).U.card) ∧
    Fintype.card (AugIntersectionPattern.GluedVerts α) ≤ 3 * D_V ∧
    ∑ i : Fin (2 * j + 1), (α i).vertexExcess = chainVertexExcessSum x₀.1.1 x₀.1.2 := by
  classical
  intro α x₀
  have hx₀v := (fullPermOrbitRep_props orb).2.1
  have hlen₀ := isValidMidIntChainSk_length (mem_fullChainItems.mp hx₀v).1
  obtain ⟨hval, hU⟩ := mem_fullChainItems.mp hx₀v
  have hiso_fac : ∀ i : Fin (2 * j + 1),
      ∃ σ : Equiv.Perm (Fin n),
        AugShape.orbitRep (O.1 i) (fullFactorOrbits_coord_nonempty O.2 i) =
          (chainFactor x₀ hlen₀ i).mapPerm σ := fun i ↦ by
    have hOi : O.1 i = (AugShape.ofRibbon (chainFactor x₀ hlen₀ i)).ribbons n := by
      rw [← (fullPermOrbitRep_props orb).2.2.1]; unfold fullOrbitTuple; rw [dite_eq_left hlen₀]
    have hmem : AugShape.orbitRep (O.1 i) (fullFactorOrbits_coord_nonempty O.2 i) ∈
        (AugShape.ofRibbon (chainFactor x₀ hlen₀ i)).ribbons n :=
      hOi ▸ AugShape.orbitRep_mem _
    rw [AugShape.ribbons_eq_perm_orbit _ (AugShape.canonEmbed _), AugShape.ofRibbon_embed] at hmem
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem; exact ⟨σ, hσ.symm⟩
  have hmem_pair : ∀ {m : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C m ps T₀ →
      T₀ ∈ validMiddleMidSkeletons n d D_V ∧
      ∀ q ∈ ps, q.1 ∈ validLeftMidSkeletons n d D_V ∧ q.2 ∈ validLeftMidSkeletons n d D_V := by
    intro m; induction m with
    | zero => intro ps T₀ hv; obtain ⟨rfl, h1, _⟩ := hv; exact ⟨h1, by simp⟩
    | succ m ih =>
      intro ps T₀ hv
      obtain ⟨G₀, G'₀, rest, rfl, hrest, hG₀, hG'₀, _, _, _, _, _⟩ := hv
      obtain ⟨hT, hq⟩ := ih hrest
      refine ⟨hT, fun q hqm ↦ ?_⟩
      rcases List.mem_cons.mp hqm with rfl | hqr
      · exact ⟨hG₀, hG'₀⟩
      · exact hq q hqr
  obtain ⟨hT₀v, hpair⟩ := hmem_pair hval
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
  have h1 : ∀ i : Fin (2 * j + 1), (α i).IsPermissibleShape d ∧
      (α i).HasPermissibleIndicators ∧ (α i).v ≤ D_V := fun i ↦ by
    obtain ⟨σ, hσ⟩ := hiso_fac i
    have hroles := chainFactorList_roles x₀.1.1 x₀.2 i.1
      (by rw [chainFactorList_length, hlen₀]; exact i.2)
    have hα_eq : α i = AugShape.ofRibbon ((chainFactor x₀ hlen₀ i).mapPerm σ) := by
      unfold α fullFactorShape; rw [hσ]
    rw [hα_eq]
    by_cases hij : i.1 = j
    · have hfac : chainFactor x₀ hlen₀ i = x₀.2 := hroles.1 (hij.trans hlen₀.symm)
      rw [hfac]
      have hperm := ofRibbon_isPermissibleShape_of_middle (hM_inv σ x₀.1.2 hT₀v)
        ((mem_permMiddleOfMidSet_mapPerm σ x₀.1.2 x₀.2).mpr hU)
      have hsk := (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hT₀v).2.2 hU).2.1
      have hVle : x₀.1.2.V.card ≤ D_V :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀v).1).2.2.2
      refine ⟨hperm, hperm.hasPermissibleIndicators, ?_⟩
      rw [(ofRibbon_map_fields _).1]; change (x₀.2.V.map σ.toEmbedding).card ≤ D_V
      have hVeq : x₀.2.V = x₀.1.2.V := congrArg Ribbon.V hsk
      rw [Finset.card_map, hVeq]; exact hVle
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · obtain ⟨q, hq, hfac⟩ := hroles.2.1 (by rw [hlen₀]; exact hlt)
        change chainFactor x₀ hlen₀ i = augLeftOfMid q.1 at hfac
        rw [hfac, ← augLeftOfMid_mapPerm σ]
        have hperm := ofRibbon_isPermissibleShape_of_left (hL_inv σ q.1 (hpair q hq).1)
        have hVle : q.1.V.card ≤ D_V :=
          (mem_properRibbonsLe.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (hpair q hq).1).1).1).2.2.2
        refine ⟨hperm, hperm.hasPermissibleIndicators, ?_⟩
        rw [(ofRibbon_map_fields _).1]; change (q.1.V.map σ.toEmbedding).card ≤ D_V
        rw [Finset.card_map]; exact hVle
      · obtain ⟨q, hq, hfac⟩ := hroles.2.2 (by rw [hlen₀]; exact hgt)
        change chainFactor x₀ hlen₀ i = (augLeftOfMid q.2).transpose at hfac
        rw [hfac, AugRibbon.transpose_mapPerm, ← augLeftOfMid_mapPerm σ]
        have hperm :=
          (ofRibbon_isPermissibleShape_of_left_transpose (hL_inv σ q.2 (hpair q hq).2)).1
        have hVle : q.2.V.card ≤ D_V :=
          (mem_properRibbonsLe.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (hpair q hq).2).1).1).2.2.2
        refine ⟨hperm, hperm.hasPermissibleIndicators, ?_⟩
        rw [(ofRibbon_map_fields _).1]; change (q.2.V.map σ.toEmbedding).card ≤ D_V
        rw [Finset.card_map]; exact hVle
  have hcomp : ∀ r : Fin (2 * j), (α r.castSucc).V.card = (α r.succ).U.card := fun r ↦ by
    have hc := (chainFactorList_composable hval hU).2.2 r.1
      (by rw [chainFactorList_length, hlen₀]; omega)
    have hφ := fullPermOrbitFactorEmbeds_spec orb
    have h1' : (α r.castSucc).V.card = (chainFactor x₀ hlen₀ r.castSucc).B.card := by
      dsimp only [α]; rw [← hφ r.castSucc]; simp
    have h2' : (α r.succ).U.card = (chainFactor x₀ hlen₀ r.succ).A.card := by
      dsimp only [α]; rw [← hφ r.succ]; simp
    rw [h1', h2']; exact congrArg Finset.card hc
  have hcard_fac : ∀ i : Fin (2 * j + 1),
      (α i).v = (chainFactor x₀ hlen₀ i).V.card ∧
      (α i).U.card = (chainFactor x₀ hlen₀ i).A.card ∧
      (α i).V.card = (chainFactor x₀ hlen₀ i).B.card := fun i ↦ by
    have hφ := fullPermOrbitFactorEmbeds_spec orb i
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [α]; rw [← hφ]; simp
    · dsimp only [α]; rw [← hφ]; simp
    · dsimp only [α]; rw [← hφ]; simp
  have hrec : ∀ {m : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n} {U : AugRibbon n},
      IsValidMidIntChainSk n d D_V C m ps T₀ → U ∈ permMiddleOfMidSet T₀ →
      ((chainFactorList ps U).map fun R ↦ R.V.card).sum = T₀.V.card + chainPairVertSum ps ∧
      ((chainFactorList ps U).tail.map fun R ↦ R.A.card).sum =
        (ps.map fun q ↦ q.1.B.card + q.2.B.card).sum ∧
      ((chainFactorList ps U).map fun R ↦
          (R.V.card : ℝ) - ((R.A.card + R.B.card : ℕ) : ℝ) / 2).sum =
        chainVertexExcessSum ps T₀ := by
    intro m; induction m with
    | zero =>
      intro ps T₀ U hv hUm; obtain ⟨rfl, hTv, _⟩ := hv
      have hsk := (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hTv).2.2 hUm).2.1
      have hUV : U.V = T₀.V := congrArg Ribbon.V hsk
      have hUA : U.A = T₀.A := congrArg Ribbon.A hsk
      have hUB : U.B = T₀.B := congrArg Ribbon.B hsk
      simp [hUV, hUA, hUB]
    | succ m ih =>
      intro ps T₀ U hv hUm
      obtain ⟨G₀, G'₀, rest, rfl, hrest, _, _, hmid, _, _, _, _⟩ := hv
      obtain ⟨hVih, hAih, hEih⟩ := ih hrest hUm
      have hsk := (mem_permMiddleOfMidSet_props (isValidMidIntChainSk_pieces hrest).1 hUm).2.1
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
        List.map_append, List.map_nil,
          List.sum_cons, List.sum_append, List.sum_nil, add_zero, hVih,
            chainPairVertSum_cons,
          AugRibbon.transpose_V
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
        List.map_append, List.map_nil,
          List.sum_cons, List.sum_append, List.sum_nil, add_zero, hEih,
            chainVertexExcessSum_cons,
          AugRibbon.transpose_V, AugRibbon.transpose_A, AugRibbon.transpose_B
            ]
        change ((G₀.V.card : ℝ) - ((G₀.A.card + G₀.B.card : ℕ) : ℝ) / 2) +
            (chainVertexExcessSum rest T₀ +
              ((G'₀.V.card : ℝ) - ((G'₀.B.card + G'₀.A.card : ℕ) : ℝ) / 2)) = _
        rw [Nat.add_comm G'₀.B.card G'₀.A.card]; ring
  obtain ⟨hVs, hAs, hEs⟩ := hrec hval hU
  have hps_split : ∀ ps : List (Ribbon n × Ribbon n),
      chainPairVertSum ps = ((ps.map Prod.fst).map fun R ↦ R.V.card).sum +
        ((ps.map Prod.snd).map fun R ↦ R.V.card).sum ∧
      (ps.map fun q ↦ q.1.B.card + q.2.B.card).sum =
        ((ps.map Prod.fst).map fun R ↦ R.B.card).sum +
        ((ps.map Prod.snd).map fun R ↦ R.B.card).sum ∧
      ((ps.map Prod.fst).map fun R ↦ R.B.card).sum ≤
        ((ps.map Prod.fst).map fun R ↦ R.V.card).sum ∧
      ((ps.map Prod.snd).map fun R ↦ R.B.card).sum ≤
        ((ps.map Prod.snd).map fun R ↦ R.V.card).sum := by
    intro ps; induction ps with
    | nil => simp
    | cons q rest ih =>
      rcases q with ⟨G₀, G'₀⟩
      obtain ⟨ha, hb, hc, hd'⟩ := ih
      have hb1 : G₀.B.card ≤ G₀.V.card := Finset.card_le_card G₀.hB
      have hb2 : G'₀.B.card ≤ G'₀.V.card := Finset.card_le_card G'₀.hB
      simp only [chainPairVertSum_cons, List.map_cons, List.sum_cons]; omega
  have hsub_le_pv : ∀ L : List (Ribbon n),
      (L.map fun R ↦ R.V.card).sum - (L.map fun R ↦ R.B.card).sum ≤ properVertsList L := by
    intro L; induction L with
    | nil => simp
    | cons R rest ih =>
      cases rest with
      | nil => simp
      | cons R₂ rs =>
        simp only [List.map_cons, List.sum_cons, properVertsList_cons,
          properVertsWith_cons] at ih ⊢
        have hRB : R.B.card ≤ R.V.card := Finset.card_le_card R.hB; omega
  have hbounds : x₀.1.2.V.card ≤ D_V ∧ properVertsList (x₀.1.1.map Prod.fst) ≤ D_V ∧
      properVertsList (x₀.1.1.map Prod.snd) ≤ D_V := by
    cases j with
    | zero =>
      obtain ⟨hEq, hTv, _⟩ := hval
      refine ⟨(mem_properRibbonsLe.mp (Finset.mem_filter.mp hTv).1).2.2.2, ?_, ?_⟩
      · change properVertsList ((fullPermOrbitRep orb).1.1.map Prod.fst) ≤ D_V
        simp [hEq]
      · change properVertsList ((fullPermOrbitRep orb).1.1.map Prod.snd) ≤ D_V
        simp [hEq]
    | succ j' =>
      obtain ⟨G₀, G'₀, rest, hEq, _, _, _, _, hV1, hV2, _, _⟩ := hval
      refine ⟨(mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀v).1).2.2.2, ?_, ?_⟩
      · change properVertsList ((fullPermOrbitRep orb).1.1.map Prod.fst) ≤ D_V
        rw [hEq]; exact hV1
      · change properVertsList ((fullPermOrbitRep orb).1.1.map Prod.snd) ≤ D_V
        rw [hEq]; exact hV2
  have hgl : ((chainFactorList x₀.1.1 x₀.2).map fun R ↦ R.V.card).sum -
      ((chainFactorList x₀.1.1 x₀.2).tail.map fun R ↦ R.A.card).sum ≤ 3 * D_V := by
    rw [hVs, hAs]
    have hps := hps_split (fullPermOrbitRep orb).1.1
    have hp1 := hsub_le_pv ((fullPermOrbitRep orb).1.1.map Prod.fst)
    have hp2 := hsub_le_pv ((fullPermOrbitRep orb).1.1.map Prod.snd)
    dsimp only [x₀] at hbounds; omega
  have hLlen : (chainFactorList x₀.1.1 x₀.2).length = 2 * j + 1 := by
    rw [chainFactorList_length, hlen₀]
  have hsum_V : ∑ i : Fin (2 * j + 1), (α i).v =
      ((chainFactorList x₀.1.1 x₀.2).map fun R ↦ R.V.card).sum := by
    rw [Finset.sum_congr rfl fun i _ ↦ (hcard_fac i).1, ← List.sum_ofFn]
    congr 1; apply List.ext_getElem
    · simp [hLlen]
    · intro idx hi1 hi2; simp only [List.getElem_ofFn, List.getElem_map, chainFactor_eq]
  have hsum_U : ∑ r : Fin (2 * j), (α r.succ).U.card =
      ((chainFactorList x₀.1.1 x₀.2).tail.map fun R ↦ R.A.card).sum := by
    rw [Finset.sum_congr rfl fun r _ ↦ (hcard_fac r.succ).2.1, ← List.sum_ofFn]
    congr 1; apply List.ext_getElem
    · simp [hLlen]
    · intro idx hi1 hi2; simp only [List.getElem_ofFn, List.getElem_map, List.getElem_tail,
        chainFactor_eq]; rfl
  have hsum_ex : ∑ i : Fin (2 * j + 1), (α i).vertexExcess =
      ((chainFactorList x₀.1.1 x₀.2).map fun R ↦
        (R.V.card : ℝ) - ((R.A.card + R.B.card : ℕ) : ℝ) / 2).sum := by
    have h1' : ∑ i : Fin (2 * j + 1), (α i).vertexExcess =
        ∑ i : Fin (2 * j + 1), (((chainFactor x₀ hlen₀ i).V.card : ℝ) -
          (((chainFactor x₀ hlen₀ i).A.card + (chainFactor x₀ hlen₀ i).B.card : ℕ) : ℝ) / 2) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [AugShape.vertexExcess_eq]
        rw [(hcard_fac i).2.1, (hcard_fac i).2.2, (hcard_fac i).1]
    rw [h1', ← List.sum_ofFn]; congr 1; apply List.ext_getElem
    · simp [hLlen]
    · intro idx hi1 hi2; simp only [List.getElem_ofFn, List.getElem_map, chainFactor_eq]
  refine ⟨h1, hcomp, ?_, by rw [hsum_ex]; exact hEs⟩
  rw [AugIntersectionPattern.card_gluedVerts, hsum_V, hsum_U]; exact hgl

/-- Dense-regime per-pattern budget denominator (no sparsity filter). -/
@[expose] noncomputable def densePatDenom {n d D_V C j : ℕ}
    (O : {O // O ∈ fullFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ fullPermOrbits O}) : ℝ :=
  let α := fullFactorShape O
  let P := fullPermOrbitPattern orb
  let E_sum := ∑ i : Fin (2 * j + 1), (α i).vertexExcess
  (∏ i : Fin (2 * j + 1), cDenseWithTriv D_V (α i)) *
    (2 : ℝ) ^ (P.numIntersections + 1) *
    (4 * (d : ℝ)) ^ E_sum *
    (((3 * D_V : ℕ) : ℝ)) ^ P.numIntersections

/-- Formula for `densePatDenom`. -/
theorem densePatDenom_eq {n d D_V C j : ℕ}
    (O : {O // O ∈ fullFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ fullPermOrbits O}) :
    densePatDenom O orb =
      (∏ i : Fin (2 * j + 1), cDenseWithTriv D_V (fullFactorShape O i)) *
        (2 : ℝ) ^ ((fullPermOrbitPattern orb).numIntersections + 1) *
        (4 * (d : ℝ)) ^ (∑ i : Fin (2 * j + 1), (fullFactorShape O i).vertexExcess) *
        (((3 * D_V : ℕ) : ℝ)) ^ (fullPermOrbitPattern orb).numIntersections := rfl

/-- `densePatDenom O orb > 0` whenever `1 ≤ d` and `1 ≤ D_V`. -/
theorem densePatDenom_pos {n d D_V C j : ℕ} (hd : 1 ≤ d) (hDV : 1 ≤ D_V)
    (O : {O // O ∈ fullFactorOrbits n d D_V C j})
    (orb : {orb // orb ∈ fullPermOrbits O}) : 0 < densePatDenom O orb := by
  unfold densePatDenom
  have hprod : 0 < ∏ i : Fin (2 * j + 1), cDenseWithTriv D_V (fullFactorShape O i) :=
    Finset.prod_pos fun i _ ↦ cDenseWithTriv_pos D_V _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hDV_pos : (0 : ℝ) < ((3 * D_V : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * D_V by omega)
  positivity

/-- Sum of `(densePatDenom O orb)⁻¹` over all `(O, orb)` at depth `j` is at most `1`. -/
theorem sum_inv_densePatDenom_le_one {n d D_V C j : ℕ} (hd : 1 ≤ d) (hDV : 1 ≤ D_V) :
    ∑ O ∈ (fullFactorOrbits n d D_V C j).attach,
      ∑ orb ∈ (fullPermOrbits O).attach, (densePatDenom O orb)⁻¹ ≤ 1 := by
  classical
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := fun m ↦ by
    have h1 : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((2 : ℝ) ^ (k + 1))⁻¹ = 1 - ((2 : ℝ) ^ m)⁻¹ := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hne]; ring
    rw [h1 m]; linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ by positivity]
  have hO_bound : ∀ O : {O // O ∈ fullFactorOrbits n d D_V C j},
      ∑ orb ∈ (fullPermOrbits O).attach, (densePatDenom O orb)⁻¹ ≤
        ∏ i : Fin (2 * j + 1), (cDenseWithTriv D_V (fullFactorShape O i))⁻¹ := fun O ↦ by
    set α := fullFactorShape O
    set C_prod := ∏ i : Fin (2 * j + 1), cDenseWithTriv D_V (α i)
    set E_sum := ∑ i : Fin (2 * j + 1), (α i).vertexExcess
    have hC_pos : 0 < C_prod := Finset.prod_pos fun i _ ↦ cDenseWithTriv_pos D_V _
    have hmaps : ∀ orb ∈ (fullPermOrbits O).attach,
        (fullPermOrbitPattern orb).numIntersections ∈ Finset.range (3 * D_V + 1) := fun orb _ ↦ by
      have hgl : Fintype.card (AugIntersectionPattern.GluedVerts α) ≤ 3 * D_V :=
        (fullFactorShape_props O orb).2.2.1
      have hle : (fullPermOrbitPattern orb).numIntersections ≤
          Fintype.card (AugIntersectionPattern.GluedVerts α) := Nat.sub_le ..
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hk_bound : ∀ k ∈ Finset.range (3 * D_V + 1),
        ∑ orb ∈ (fullPermOrbits O).attach.filter
            (fun orb ↦ (fullPermOrbitPattern orb).numIntersections = k), (densePatDenom O orb)⁻¹ ≤
          C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹ := fun k _ ↦ by
      let S_k := (fullPermOrbits O).attach.filter
        fun orb ↦ (fullPermOrbitPattern orb).numIntersections = k
      by_cases hne : S_k.Nonempty
      · obtain ⟨orb₀, _⟩ := hne
        have hprops := fullFactorShape_props O orb₀
        let Pset := S_k.image fullPermOrbitPattern
        have hinj : Set.InjOn fullPermOrbitPattern (S_k : Set {orb // orb ∈ fullPermOrbits O}) :=
          fun o₁ _ o₂ _ hEq ↦ fullPermOrbits_patterns_nonequiv
            (by rw [hEq]; exact AugIntersectionPattern.patternEquiv_refl _)
        have hPcard : S_k.card = Pset.card := (Finset.card_image_of_injOn hinj).symm
        have hcnt := AugIntersectionPattern.count_nonequivalent_intersection_patterns
          (D_SoS := d) (D_V := D_V) (k := k) hd hprops.2.1
          (fun i ↦ (hprops.1 i).2.1) (fun i ↦ (hprops.1 i).1.2.1) (fun i ↦ (hprops.1 i).1.2.2.1)
          hprops.2.2.1 Pset
          (fun P hP ↦ by
            obtain ⟨orb, horb, rfl⟩ := Finset.mem_image.mp hP
            exact (Finset.mem_filter.mp horb).2)
          (fun P₁ h₁ P₂ h₂ heq ↦ by
            obtain ⟨o₁, _, rfl⟩ := Finset.mem_image.mp h₁
            obtain ⟨o₂, _, rfl⟩ := Finset.mem_image.mp h₂
            rw [fullPermOrbits_patterns_nonequiv heq])
        have hSk_le : (S_k.card : ℝ) ≤ (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k := by
          rw [hPcard]; simpa only [E_sum, AugShape.vertexExcess_eq] using hcnt
        have hconst : ∀ orb ∈ S_k, (densePatDenom O orb)⁻¹ =
            (C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹) *
              ((4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k)⁻¹ := fun orb horb ↦ by
          have hk_eq : (fullPermOrbitPattern orb).numIntersections = k :=
            (Finset.mem_filter.mp horb).2
          unfold densePatDenom; dsimp only; rw [hk_eq]; simp only [_root_.mul_inv_rev]; ring
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hNpos : 0 < (4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k := by
          have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          have : (0 : ℝ) < ((3 * D_V : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 3 * D_V by omega)
          positivity
        calc (S_k.card : ℝ) * ((C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹) *
                ((4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k)⁻¹)
            = (C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹) *
                ((S_k.card : ℝ) * ((4 * (d : ℝ)) ^ E_sum * (((3 * D_V : ℕ) : ℝ)) ^ k)⁻¹) := by ring
          _ ≤ (C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← div_eq_mul_inv, div_le_one hNpos]; exact hSk_le
          _ = _ := mul_one _
      · change ∑ orb ∈ S_k, (densePatDenom O orb)⁻¹ ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    calc ∑ k ∈ Finset.range (3 * D_V + 1), _
        ≤ ∑ k ∈ Finset.range (3 * D_V + 1), C_prod⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹ :=
          Finset.sum_le_sum hk_bound
      _ = C_prod⁻¹ * ∑ k ∈ Finset.range (3 * D_V + 1), ((2 : ℝ) ^ (k + 1))⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ C_prod⁻¹ * 1 := mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
      _ = ∏ i : Fin (2 * j + 1), (cDenseWithTriv D_V (α i))⁻¹ := by
          rw [mul_one, Finset.prod_inv_distrib]
  -- Now bound `∑ O, ∏ i, (cDenseWithTriv D_V (fullFactorShape O i))⁻¹ ≤ 1`:
  let coords : Fin (2 * j + 1) → Finset (Finset (AugRibbon n)) := fun i ↦
    (fullFactorOrbits n d D_V C j).image fun O ↦ O i
  have hcoord_ne : ∀ i : Fin (2 * j + 1), ∀ S ∈ coords i, S.Nonempty := fun i S hS ↦ by
    obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hS; exact fullFactorOrbits_coord_nonempty hO i
  let shpOf : Finset (AugRibbon n) → AugShape := fun S ↦
    if h : S.Nonempty then AugShape.ofRibbon (AugShape.orbitRep S h) else ⟨0, 0, ∅, ∅, ∅, 0⟩
  have hcoord_sum : ∀ i : Fin (2 * j + 1),
      ∑ S ∈ coords i, (cDenseWithTriv D_V (shpOf S))⁻¹ ≤ 1 := fun i ↦ by
    have hprops_S : ∀ S ∈ coords i, ∃ O : {O // O ∈ fullFactorOrbits n d D_V C j},
        O.1 i = S ∧ shpOf S = fullFactorShape O i := fun S hS ↦ by
      obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hS
      refine ⟨⟨O, hO⟩, rfl, ?_⟩
      unfold shpOf fullFactorShape; rw [dite_eq_left (fullFactorOrbits_coord_nonempty hO i)]
    have hinj : Set.InjOn shpOf (coords i : Set (Finset (AugRibbon n))) := by
      intro S₁ h₁ S₂ h₂ hEq
      obtain ⟨O₁, hO₁, hsh₁⟩ := hprops_S S₁ h₁
      obtain ⟨O₂, hO₂, hsh₂⟩ := hprops_S S₂ h₂
      have hr1 := fullFactorShape_ribbons O₁ i
      have hr2 := fullFactorShape_ribbons O₂ i
      rw [← hO₁, ← hO₂, ← hr1, ← hr2, ← hsh₁, ← hsh₂, hEq]
    rw [← Finset.sum_image (f := fun α ↦ (cDenseWithTriv D_V α)⁻¹) hinj]
    refine sum_inv_cDenseWithTriv_le_one (d := d) (D_V := D_V) ((coords i).image shpOf) ?_ ?_ ?_
    · intro α hα; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hα
      obtain ⟨O, _, hsh⟩ := hprops_S S hS
      obtain ⟨x, hx, hOx⟩ := Finset.mem_image.mp O.2
      have horb_m : (Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ x.mapPerm σ) ∈
          fullPermOrbits O := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hOx⟩)
      rw [hsh]; exact ((fullFactorShape_props O ⟨_, horb_m⟩).1 i).1
    · intro α hα; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hα
      obtain ⟨O, _, hsh⟩ := hprops_S S hS
      obtain ⟨x, hx, hOx⟩ := Finset.mem_image.mp O.2
      have horb_m : (Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ x.mapPerm σ) ∈
          fullPermOrbits O := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hOx⟩)
      rw [hsh]; exact ((fullFactorShape_props O ⟨_, horb_m⟩).1 i).2.2
    · intro α hα β hβ hiso
      obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hα
      obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hβ
      by_contra hne
      have hneS : S₁ ≠ S₂ := fun h ↦ hne (by rw [h])
      obtain ⟨O₁, hO₁, hsh₁⟩ := hprops_S S₁ hS₁
      obtain ⟨O₂, hO₂, hsh₂⟩ := hprops_S S₂ hS₂
      rw [hsh₁, hsh₂] at hiso
      exact ofRibbon_noniso_of_orbit_ne (by
        change (fullFactorShape O₁ i).ribbons n ≠ (fullFactorShape O₂ i).ribbons n
        rw [fullFactorShape_ribbons, fullFactorShape_ribbons, hO₁, hO₂]; exact hneS) hiso
  have hprod_sum : ∑ O ∈ (fullFactorOrbits n d D_V C j).attach,
        ∏ i : Fin (2 * j + 1), (cDenseWithTriv D_V (fullFactorShape O i))⁻¹ ≤ 1 := by
    have hsub : fullFactorOrbits n d D_V C j ⊆ Fintype.piFinset coords := fun O hO ↦
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_image_of_mem _ hO
    calc ∑ O ∈ (fullFactorOrbits n d D_V C j).attach,
            ∏ i : Fin (2 * j + 1), (cDenseWithTriv D_V (fullFactorShape O i))⁻¹
        = ∑ O ∈ fullFactorOrbits n d D_V C j,
            ∏ i : Fin (2 * j + 1), (cDenseWithTriv D_V (shpOf (O i)))⁻¹ := by
          rw [← Finset.sum_attach (fullFactorOrbits n d D_V C j)]
          refine Finset.sum_congr rfl fun O _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
          unfold shpOf fullFactorShape; rw [dite_eq_left (fullFactorOrbits_coord_nonempty O.2 i)]
      _ ≤ ∑ O ∈ Fintype.piFinset coords,
            ∏ i : Fin (2 * j + 1), (cDenseWithTriv D_V (shpOf (O i)))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (cDenseWithTriv_pos D_V _).le
      _ = ∏ i : Fin (2 * j + 1), ∑ S ∈ coords i, (cDenseWithTriv D_V (shpOf S))⁻¹ :=
          (Finset.prod_univ_sum coords fun _ S ↦ (cDenseWithTriv D_V (shpOf S))⁻¹).symm
      _ ≤ 1 := by
          have hple1 : ∀ s : Finset (Fin (2 * j + 1)),
              ∏ i ∈ s, ∑ S ∈ coords i, (cDenseWithTriv D_V (shpOf S))⁻¹ ≤ 1 := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              exact (mul_le_mul (hcoord_sum a) ih (Finset.prod_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (cDenseWithTriv_pos D_V _).le)
                (by norm_num)).trans_eq (one_mul 1)
          exact hple1 Finset.univ
  exact (Finset.sum_le_sum fun O _ ↦ hO_bound O).trans hprod_sum

end Papers.arxiv_2111_09250
