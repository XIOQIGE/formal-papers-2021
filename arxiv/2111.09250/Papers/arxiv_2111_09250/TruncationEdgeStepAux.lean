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

public import Papers.arxiv_2111_09250.TruncationEdgeInit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-`j` Edge-Truncation Auxiliaries & Sparse Conditioning (`psdness.tex` §6.7)

Prepares the exact conditioning machinery for `augTEdgeStep n d D_V C j`:
1. `augMidIntExcessSet`, `midIntExcessCondWeight`, `midIntStepCondWeight`, equivariance, `≤ 2`
   and excess-edge decay bounds, and fiberwise `vab` conditioning identities (`midInt_vab_cond_eq`,
   `midIntExcess_vab_cond_eq`).
2. `StepItem`, `stepMapPerm`, `stepComp`, `validStepItemsL`, `validStepItemsR`,
   `stepWeightL`, `stepWeightR`, and the exact sparse identity
   `augTEdgeStep_eq_sparse` (`augTEdgeStep = sparseAugTEdgeStepL + sparseAugTEdgeStepR`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Section 1: Excess-edge middle-intersection family & fiberwise conditioning -/

/-- Excess-edge middle-intersection pieces (`|midEdges| > |V| + C d`) with target `I_L`. -/
@[expose] noncomputable def augMidIntExcessSet (n d D_V C : ℕ) (I_L : Finset (Fin n)) :
    Finset (AugRibbon n) := by
  classical
  exact (augMidIntSet n d D_V (D_V ^ 2) I_L).filter fun R ↦
    R.V.card + C * d < R.toRibbon.midEdges.card

/-- `augMidIntExcessSet` is a subset of `augMidIntSet n d D_V (D_V ^ 2) I_L`. -/
theorem augMidIntExcessSet_subset {n d D_V C : ℕ} {I_L : Finset (Fin n)} :
    augMidIntExcessSet n d D_V C I_L ⊆ augMidIntSet n d D_V (D_V ^ 2) I_L :=
  Finset.filter_subset _ _

/-- `augMidIntExcessSet` is `Equiv.Perm (Fin n)`-equivariant in `I_L`. -/
theorem mem_augMidIntExcessSet_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n))
    (I_L : Finset (Fin n)) (R : AugRibbon n) :
    R.mapPerm σ ∈ augMidIntExcessSet n d D_V C (I_L.map σ.toEmbedding) ↔
      R ∈ augMidIntExcessSet n d D_V C I_L := by
  classical
  have h1 : (R.mapPerm σ).V.card + C * d < (R.mapPerm σ).toRibbon.midEdges.card ↔
      R.V.card + C * d < R.toRibbon.midEdges.card := by
    rw [AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_midEdges, Finset.card_map]
    simp
  simp only [augMidIntExcessSet, Finset.mem_filter, mem_augMidIntSet_mapPerm, h1]

/-- Conditioned weight on `10`-sparse middle-intersection pieces from `augMidIntExcessSet`. -/
noncomputable def midIntExcessCondWeight (n d D_V C : ℕ) (I_L : Finset (Fin n)) (k p : ℝ)
    (U : AugRibbon n) : ℝ :=
  condWeight 7 3 (KeepMidInt I_L) p (augMidIntExcessSet n d D_V C I_L) (stdWeight k p) U

/-- `midIntExcessCondWeight` is `Equiv.Perm (Fin n)`-equivariant jointly in `(I_L, U)`. -/
theorem midIntExcessCondWeight_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n))
    (I_L : Finset (Fin n)) (k p : ℝ) (U : AugRibbon n) :
    midIntExcessCondWeight n d D_V C (I_L.map σ.toEmbedding) k p (U.mapPerm σ) =
      midIntExcessCondWeight n d D_V C I_L k p U :=
  condWeight_mapPerm 7 3 p σ (KeepMidInt_mapPerm σ I_L) (mem_augMidIntExcessSet_mapPerm σ I_L)
    (fun R _ ↦ stdWeight_mapPerm σ k p R) U

/-- General `≤ 2 * |stdWeight|` bound for `midIntExcessCondWeight`. -/
theorem midIntExcessCondWeight_abs_le_two {n d D_V C : ℕ} {I_L : Finset (Fin n)} {k p : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    {U : AugRibbon n} (hU : U ∈ augMidIntSet n d D_V (D_V ^ 2) I_L) (hUsp : U.IsSparse 10) :
    |midIntExcessCondWeight n d D_V C I_L k p U| ≤ 2 * |stdWeight k p U| :=
  condWeight_sub_abs_le_two hp0 hp12 hsmall augMidIntExcessSet_subset hUsp
    (augMidIntSet_valid hU).2.1
    (fun _ hR ↦ ⟨(augMidIntSet_valid hR).1, (augMidIntSet_valid hR).2.2.1,
      fun F hF ↦ ((augMidIntSet_valid hR).2.2.2 F hF).1⟩)

/-- Excess decay bound for `midIntExcessCondWeight` when `U.E.card ≤ U.V.card + (C / 2) * d`. -/
theorem midIntExcessCondWeight_excess_abs_le {n d D_V C : ℕ} {I_L : Finset (Fin n)} {k p : ℝ}
    (hd : 1 ≤ d) (hC : 2 ≤ C) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    {U : AugRibbon n} (hU : U ∈ augMidIntSet n d D_V (D_V ^ 2) I_L)
    (hUcap : U.E.card ≤ U.V.card + (C / 2) * d) :
    |midIntExcessCondWeight n d D_V C I_L k p U| ≤
      2 * (4 * (D_V : ℝ) ^ 4 * p) ^ ((C / 2) * d) * |stdWeight k p U| := by
  classical
  have hm : 1 ≤ (C / 2) * d := Nat.mul_pos (by omega) hd
  refine condWeight_sub_excess_abs_le hm hp0 hp12 hsmall augMidIntExcessSet_subset
    (augMidIntSet_valid hU).2.1
    (fun _ hR ↦ ⟨(augMidIntSet_valid hR).1, (augMidIntSet_valid hR).2.2.1,
      fun F hF ↦ ((augMidIntSet_valid hR).2.2.2 F hF).1⟩) ?_
  intro R hRm hsubR
  have hRgt : R.V.card + C * d < R.toRibbon.midEdges.card := (Finset.mem_filter.mp hRm).2
  have hmid_le : R.toRibbon.midEdges.card ≤ R.toRibbon.edgeSupport.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hUE_eq : U.toRibbon.edgeSupport.card = U.E.card :=
    Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hsubR.2.2.2.2.2.1)
  have hV_eq : U.V.card = R.V.card := congrArg Finset.card hsubR.1
  have hCd : (C / 2) * d + (C / 2) * d ≤ C * d := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d (by omega)
  omega

/-- Local conditioned weight on `augMidIntSet n d D_V C_cap I_L` (identical to
`midIntCondWeight`, transparent here for fiberwise conditioning). -/
noncomputable def midIntStepCondWeight (n d D_V C_cap : ℕ) (I_L : Finset (Fin n)) (k p : ℝ)
    (U : AugRibbon n) : ℝ :=
  condWeight 7 3 (KeepMidInt I_L) p (augMidIntSet n d D_V C_cap I_L) (stdWeight k p) U

/-- `midIntStepCondWeight` is `Equiv.Perm (Fin n)`-equivariant jointly in `(I_L, U)`. -/
theorem midIntStepCondWeight_mapPerm {n d D_V C_cap : ℕ} (σ : Equiv.Perm (Fin n))
    (I_L : Finset (Fin n)) (k p : ℝ) (U : AugRibbon n) :
    midIntStepCondWeight n d D_V C_cap (I_L.map σ.toEmbedding) k p (U.mapPerm σ) =
      midIntStepCondWeight n d D_V C_cap I_L k p U :=
  condWeight_mapPerm 7 3 p σ (KeepMidInt_mapPerm σ I_L) (mem_augMidIntSet_mapPerm σ I_L)
    (fun R _ ↦ stdWeight_mapPerm σ k p R) U

/-- Uniform factor-`2` bound for `midIntStepCondWeight`. -/
theorem midIntStepCondWeight_abs_le_two {n d D_V C_cap : ℕ} {I_L : Finset (Fin n)} {k p : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    {U : AugRibbon n} (hU : U ∈ augMidIntSet n d D_V C_cap I_L) (hUsp : U.IsSparse 10) :
    |midIntStepCondWeight n d D_V C_cap I_L k p U| ≤ 2 * |stdWeight k p U| :=
  condWeight_sub_abs_le_two hp0 hp12 hsmall (Finset.Subset.refl _) hUsp
    (augMidIntSet_valid hU).2.1
    (fun _ hR ↦ ⟨(augMidIntSet_valid hR).1, (augMidIntSet_valid hR).2.2.1,
      fun F hF ↦ ((augMidIntSet_valid hR).2.2.2 F hF).1⟩)

/-- Fiberwise conditioning of `augMidIntSet n d D_V C_cap I_L` for fixed `vab`. -/
theorem midInt_vab_cond_eq {n d D_V C_cap : ℕ} {I_L : Finset (Fin n)} {k p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {ω : NonDiagEdge n → Bool}
    (hsparse : IsLocallySparse D_V 7 ω) (v : VAB n) :
    ∑ U ∈ (augMidIntSet n d D_V C_cap I_L).filter (fun U ↦ U.vab = v),
        stdWeight k p U • U.subMatrix d p ω =
      ∑ U ∈ (@Finset.filter _ (AugRibbon.IsSparse 10) (Classical.decPred _)
            (augMidIntSet n d D_V C_cap I_L)).filter
          (fun U ↦ U.vab = v),
        midIntStepCondWeight n d D_V C_cap I_L k p U • U.subMatrix d p ω := by
  classical
  set 𝒮 := (augMidIntSet n d D_V C_cap I_L).filter fun R ↦ R.vab = v
  have hvalid : ∀ R ∈ 𝒮, R.toRibbon.IsProper ∧ R.V.card ≤ D_V ∧
      (validResFinset (KeepMidInt I_L) R).Nonempty ∧
      ∀ F ∈ validResFinset (KeepMidInt I_L) R,
        (F.card ≤ 3 * R.nonABVerts.card ∧
          R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts) ∧
        ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport),
          F ⊆ E' → R.withEdges E' hE' ∈ 𝒮 := by
    intro R hR
    obtain ⟨hRm, hRv⟩ := Finset.mem_filter.mp hR
    obtain ⟨hp, hV, hne, hres⟩ := augMidIntSet_valid hRm
    exact ⟨hp, hV, hne, fun F hF ↦ ⟨(hres F hF).1, fun E' hE' hFE' ↦
      Finset.mem_filter.mpr ⟨(hres F hF).2 E' hE' hFE', hRv⟩⟩⟩
  rw [condition_family_eq (d := d) (s_base := 7) (s_res := 3) (Keep := KeepMidInt I_L)
    hp0 hp1 hsparse (stdWeight k p) hvalid]
  have hfilt : 𝒮.filter (AugRibbon.IsSparse 10) =
      ((augMidIntSet n d D_V C_cap I_L).filter (AugRibbon.IsSparse 10)).filter
        (fun U ↦ U.vab = v) := by
    ext U; simp only [𝒮, Finset.mem_filter]; tauto
  rw [hfilt]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hUv : U.vab = v := (Finset.mem_filter.mp hU).2
  congr 1
  exact condWeight_filter_vab 7 3 (KeepMidInt I_L) p (augMidIntSet n d D_V C_cap I_L)
    (stdWeight k p) (fun R hR ↦ (augMidIntSet_valid hR).1) v hUv

/-- Fiberwise conditioning of `augMidIntExcessSet n d D_V C I_L` for fixed `vab`. -/
theorem midIntExcess_vab_cond_eq {n d D_V C : ℕ} {I_L : Finset (Fin n)} {k p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {ω : NonDiagEdge n → Bool}
    (hsparse : IsLocallySparse D_V 7 ω) (v : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :
    ∑ U ∈ (augMidIntExcessSet n d D_V C I_L).filter (fun U ↦ U.vab = v),
        stdWeight k p U • U.subMatrix d p ω =
      ∑ U ∈ (@Finset.filter _ (AugRibbon.IsSparse 10) (Classical.decPred _)
            (augMidIntSet n d D_V (D_V ^ 2) I_L)).filter
          (fun U ↦ U.vab = v),
        midIntExcessCondWeight n d D_V C I_L k p U • U.subMatrix d p ω := by
  classical
  set 𝒮 := (augMidIntSet n d D_V (D_V ^ 2) I_L).filter fun R ↦ R.vab = v
  set 𝒮_sub := (augMidIntExcessSet n d D_V C I_L).filter fun R ↦ R.vab = v
  have hsub : 𝒮_sub ⊆ 𝒮 := Finset.filter_subset_filter _ augMidIntExcessSet_subset
  have hvalid : ∀ R ∈ 𝒮, R.toRibbon.IsProper ∧ R.V.card ≤ D_V ∧
      (validResFinset (KeepMidInt I_L) R).Nonempty ∧
      ∀ F ∈ validResFinset (KeepMidInt I_L) R,
        (F.card ≤ 3 * R.nonABVerts.card ∧
          R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts) ∧
        ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport),
          F ⊆ E' → R.withEdges E' hE' ∈ 𝒮 := by
    intro R hR
    obtain ⟨hRm, hRv⟩ := Finset.mem_filter.mp hR
    obtain ⟨hp, hV, hne, hres⟩ := augMidIntSet_valid hRm
    exact ⟨hp, hV, hne, fun F hF ↦ ⟨(hres F hF).1, fun E' hE' hFE' ↦
      Finset.mem_filter.mpr ⟨(hres F hF).2 E' hE' hFE', hRv⟩⟩⟩
  rw [condition_subfamily_eq (d := d) (s_base := 7) (s_res := 3) (Keep := KeepMidInt I_L)
    hp0 hp1 hsparse hsub (stdWeight k p) hvalid]
  have hfilt : 𝒮.filter (AugRibbon.IsSparse 10) =
      ((augMidIntSet n d D_V (D_V ^ 2) I_L).filter (AugRibbon.IsSparse 10)).filter
        (fun U ↦ U.vab = v) := by
    ext U; simp only [𝒮, Finset.mem_filter]; tauto
  rw [hfilt]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hUv : U.vab = v := (Finset.mem_filter.mp hU).2
  congr 1
  exact condWeight_filter_vab 7 3 (KeepMidInt I_L) p (augMidIntExcessSet n d D_V C I_L)
    (stdWeight k p) (fun R hR ↦ (augMidIntSet_valid (augMidIntExcessSet_subset hR)).1) v hUv

/-! ### Section 3: `StepItem`, permutation action, composite ribbon, and `augTEdgeStep_eq_sparse` -/

/-- A sparse edge-truncation step item `((U_L, U_L'), x_in)` consisting of outer left ribbons
`U_L, U_L'` and a depth-`(j + 1)` inner chain item `x_in`. -/
abbrev StepItem (n : ℕ) := (AugRibbon n × AugRibbon n) × ChainItem n

/-- Diagonal `Equiv.Perm (Fin n)` action on `StepItem n`. -/
@[expose] def stepMapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : StepItem n) : StepItem n :=
  ((y.1.1.mapPerm σ, y.1.2.mapPerm σ), y.2.mapPerm σ)

/-- Explicit formula for `stepMapPerm`. -/
theorem stepMapPerm_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : StepItem n) :
    stepMapPerm σ y = ((y.1.1.mapPerm σ, y.1.2.mapPerm σ), y.2.mapPerm σ) := rfl

/-- Composition law for `stepMapPerm`. -/
theorem stepMapPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (y : StepItem n) :
    stepMapPerm σ (stepMapPerm τ y) = stepMapPerm (σ * τ) y := by
  simp [stepMapPerm, AugRibbon.mapPerm_mul, ChainItem.mapPerm_mul]

/-- Identity law for `stepMapPerm`. -/
theorem stepMapPerm_one {n : ℕ} (y : StepItem n) : stepMapPerm 1 y = y := by
  simp [stepMapPerm, AugRibbon.mapPerm_one, ChainItem.mapPerm_one]

/-- `stepMapPerm σ` is injective. -/
theorem stepMapPerm_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (stepMapPerm (n := n) σ) := fun y₁ y₂ h ↦ by
  have h' := congrArg (stepMapPerm σ⁻¹) h
  simpa [stepMapPerm_mul, stepMapPerm_one] using h'

/-- Composite augmented ribbon `U_L ∘ augChainOfSk x_in.1.1 x_in.2 ∘ U_L'ᵀ` of a step item. -/
@[expose] def stepComp {n : ℕ} (y : StepItem n) : AugRibbon n :=
  tVertInitComp ((y.1.1, augChainOfSk y.2.1.1 y.2.2), y.1.2)

/-- `stepComp` commutes with `stepMapPerm`. -/
theorem stepComp_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : StepItem n) :
    stepComp (stepMapPerm σ y) = (stepComp y).mapPerm σ := by
  unfold stepComp stepMapPerm
  dsimp only [ChainItem.mapPerm_eq]
  rw [augChainOfSk_mapPerm σ y.2.1.1 y.2.2]
  exact tVertInitComp_mapPerm σ ((y.1.1, augChainOfSk y.2.1.1 y.2.2), y.1.2)

/-- Matrix product identity for `stepComp y`. -/
theorem stepComp_subMatrix {n d : ℕ} (p : ℝ) (ω : NonDiagEdge n → Bool) {y : StepItem n}
    (h1 : y.1.1.B = (augChainOfSk y.2.1.1 y.2.2).A)
    (h2 : (augChainOfSk y.2.1.1 y.2.2).B = y.1.2.B)
    (hB1 : y.1.1.B.card ≤ d) (hB2 : (augChainOfSk y.2.1.1 y.2.2).B.card ≤ d) :
    y.1.1.subMatrix d p ω * (augChainOfSk y.2.1.1 y.2.2).subMatrix d p ω *
      (y.1.2.subMatrix d p ω)ᵀ = (stepComp y).subMatrix d p ω := by
  rw [AugRibbon.subMatrix_transpose,
    AugRibbon.subMatrix_mul d p y.1.1 (augChainOfSk y.2.1.1 y.2.2) h1 hB1 ω,
    AugRibbon.subMatrix_mul d p (y.1.1.comp (augChainOfSk y.2.1.1 y.2.2) h1) y.1.2.transpose
      h2 hB2 ω]
  rfl

/-- Sparse step items for the left-excess branch (`badL`): `U_L, U_L'` are `9`-sparse left
ribbons, `x_in = ((G₀, G'₀) :: rest₀, T₀, U_T)` has `G₀, G'₀` `10`-sparse, `(rest₀, T₀)` in
`sparseValidMidIntChainsSk n d D_V C j`, and `U_T` `10`-sparse in `permMiddleOfMidSet T₀`. -/
@[expose] noncomputable def validStepItemsL (n d D_V C j : ℕ) : Finset (StepItem n) := by
  classical
  let Ls := (augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)
  let inners := (validChainItems n d D_V (D_V ^ 2) (j + 1)).filter fun x ↦
    match x.1.1 with
    | [] => False
    | _ :: rest₀ => (rest₀, x.1.2) ∈ sparseValidMidIntChainsSk n d D_V C j
  exact ((Ls ×ˢ Ls) ×ˢ inners).filter fun y ↦
    IsProperlyComposableTriple y.1.1.toRibbon (augChainOfSk y.2.1.1 y.2.2).toRibbon y.1.2.toRibbon ∧
    properVertsWith y.1.1.toRibbon (y.2.1.1.map Prod.fst) ≤ D_V ∧
    properVertsWith y.1.2.toRibbon (y.2.1.1.map Prod.snd) ≤ D_V

/-- Sparse step items for the right-excess branch (`badR`): same as `validStepItemsL` with the
additional edge cap `G₀.midEdges.card ≤ G₀.V.card + C * d` on the outermost left intersection
piece `G₀`. -/
@[expose] noncomputable def validStepItemsR (n d D_V C j : ℕ) : Finset (StepItem n) := by
  classical
  exact (validStepItemsL n d D_V C j).filter fun y ↦
    match y.2.1.1 with
    | [] => False
    | (G₀, _) :: _ => G₀.midEdges.card ≤ G₀.V.card + C * d

/-- Every `y ∈ validStepItemsL` has `y.2 ∈ validChainItems n d D_V (D_V ^ 2) (j + 1)`. -/
theorem validStepItemsL_props {n d D_V C j : ℕ} {y : StepItem n}
    (hy : y ∈ validStepItemsL n d D_V C j) :
    y.1.1 ∈ augLeftSet n d D_V ∧ y.1.1.IsSparse 9 ∧
    y.1.2 ∈ augLeftSet n d D_V ∧ y.1.2.IsSparse 9 ∧
    y.2 ∈ validChainItems n d D_V (D_V ^ 2) (j + 1) ∧
    (∃ G₀ G'₀ rest₀, y.2.1.1 = (G₀, G'₀) :: rest₀ ∧
      (rest₀, y.2.1.2) ∈ sparseValidMidIntChainsSk n d D_V C j) ∧
    IsProperlyComposableTriple y.1.1.toRibbon (augChainOfSk y.2.1.1 y.2.2).toRibbon y.1.2.toRibbon ∧
    properVertsWith y.1.1.toRibbon (y.2.1.1.map Prod.fst) ≤ D_V ∧
    properVertsWith y.1.2.toRibbon (y.2.1.1.map Prod.snd) ≤ D_V := by
  classical
  obtain ⟨hprod, hpc, hpv1, hpv2⟩ := Finset.mem_filter.mp hy
  obtain ⟨hLL', hin⟩ := Finset.mem_product.mp hprod
  obtain ⟨hLf, hL'f⟩ := Finset.mem_product.mp hLL'
  obtain ⟨hL, hLsp⟩ := Finset.mem_filter.mp hLf
  obtain ⟨hL', hL'sp⟩ := Finset.mem_filter.mp hL'f
  obtain ⟨hch, hrest⟩ := Finset.mem_filter.mp hin
  refine ⟨hL, hLsp, hL', hL'sp, hch, ?_, hpc, hpv1, hpv2⟩
  cases hps : y.2.1.1 with
  | nil => simp [hps] at hrest
  | cons q rest₀ =>
    rcases q with ⟨G₀, G'₀⟩
    simp only [hps] at hrest
    exact ⟨G₀, G'₀, rest₀, rfl, hrest⟩

/-- Helper: `properVertsWith` is invariant under `Ribbon.mapPerm`. -/
theorem properVertsWith_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n)
    (gs : List (Ribbon n)) :
    properVertsWith (R.mapPerm σ) (gs.map (Ribbon.mapPerm σ)) = properVertsWith R gs := by
  induction gs generalizing R with
  | nil => simp
  | cons g rest ih =>
    simp only [List.map_cons, properVertsWith_cons, ih g]
    simp

/-- Helper: `sparseValidMidIntChainsSk` is invariant under diagonal `Ribbon.mapPerm`. -/
private lemma mem_sparseValidMidIntChainsSk_mapPerm {n d D_V C j : ℕ} (σ : Equiv.Perm (Fin n))
    (ps : List (Ribbon n × Ribbon n)) (T₀ : Ribbon n) :
    (ps.map (fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)), T₀.mapPerm σ) ∈
        sparseValidMidIntChainsSk n d D_V C j ↔
      (ps, T₀) ∈ sparseValidMidIntChainsSk n d D_V C j := by
  classical
  have hsp : ∀ R : Ribbon n, (augLeftOfMid (R.mapPerm σ)).IsSparse 10 ↔
      (augLeftOfMid R).IsSparse 10 := fun R ↦ by
    rw [augLeftOfMid_mapPerm σ R]
    simp only [AugRibbon.isSparse_iff, AugRibbon.mapPerm_nonABEdges, AugRibbon.mapPerm_nonABVerts,
      Finset.card_map]
  simp only [sparseValidMidIntChainsSk_eq, Finset.mem_filter, mem_validMidIntChainsSk,
    isValidMidIntChainSk_mapPerm]
  refine and_congr_right fun _ ↦ ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun q _ ↦ and_congr (hsp q.1) (hsp q.2)

/-- `validStepItemsL` is invariant under `stepMapPerm`. -/
theorem mem_validStepItemsL_mapPerm {n d D_V C j : ℕ} (σ : Equiv.Perm (Fin n)) (y : StepItem n) :
    stepMapPerm σ y ∈ validStepItemsL n d D_V C j ↔ y ∈ validStepItemsL n d D_V C j := by
  classical
  have hsp9 : ∀ R : AugRibbon n, (R.mapPerm σ).IsSparse 9 ↔ R.IsSparse 9 := fun R ↦ by
    simp only [AugRibbon.isSparse_iff, AugRibbon.mapPerm_nonABEdges, AugRibbon.mapPerm_nonABVerts,
      Finset.card_map]
  have hpc : IsProperlyComposableTriple (y.1.1.mapPerm σ).toRibbon
        (augChainOfSk (y.2.mapPerm σ).1.1 (y.2.mapPerm σ).2).toRibbon (y.1.2.mapPerm σ).toRibbon ↔
      IsProperlyComposableTriple y.1.1.toRibbon (augChainOfSk y.2.1.1 y.2.2).toRibbon
        y.1.2.toRibbon := by
    have hch : augChainOfSk (y.2.mapPerm σ).1.1 (y.2.mapPerm σ).2 =
        (augChainOfSk y.2.1.1 y.2.2).mapPerm σ := augChainOfSk_mapPerm σ y.2.1.1 y.2.2
    rw [hch]
    have h1 : (y.1.1.mapPerm σ).toRibbon.B = ((augChainOfSk y.2.1.1 y.2.2).mapPerm σ).toRibbon.A ↔
        y.1.1.toRibbon.B = (augChainOfSk y.2.1.1 y.2.2).toRibbon.A := by
      simp
    have h2 : ((augChainOfSk y.2.1.1 y.2.2).mapPerm σ).toRibbon.B = (y.1.2.mapPerm σ).toRibbon.B ↔
        (augChainOfSk y.2.1.1 y.2.2).toRibbon.B = y.1.2.toRibbon.B := by
      simp
    have hL : leftIntersectVerts (y.1.1.mapPerm σ).toRibbon
          ((augChainOfSk y.2.1.1 y.2.2).mapPerm σ).toRibbon (y.1.2.mapPerm σ).toRibbon =
        (leftIntersectVerts y.1.1.toRibbon (augChainOfSk y.2.1.1 y.2.2).toRibbon
          y.1.2.toRibbon).map σ.toEmbedding := by
      simp only [leftIntersectVerts_eq, AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_V,
        Ribbon.mapPerm_B,
        ← Finset.map_sdiff, ← Finset.map_union, ← Finset.map_inter]
    have hR : rightIntersectVerts (y.1.1.mapPerm σ).toRibbon
          ((augChainOfSk y.2.1.1 y.2.2).mapPerm σ).toRibbon (y.1.2.mapPerm σ).toRibbon =
        (rightIntersectVerts y.1.1.toRibbon (augChainOfSk y.2.1.1 y.2.2).toRibbon
          y.1.2.toRibbon).map σ.toEmbedding := by
      simp only [rightIntersectVerts_eq, AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_V,
        Ribbon.mapPerm_B,
        ← Finset.map_sdiff, ← Finset.map_union, ← Finset.map_inter]
    simp only [isProperlyComposableTriple_eq, h1, h2, hL, hR, Finset.map_eq_empty]
  have hpv1 : properVertsWith (y.1.1.mapPerm σ).toRibbon ((y.2.mapPerm σ).1.1.map Prod.fst) =
      properVertsWith y.1.1.toRibbon (y.2.1.1.map Prod.fst) := by
    rw [AugRibbon.mapPerm_toRibbon]
    have hmap : (y.2.mapPerm σ).1.1.map Prod.fst =
        (y.2.1.1.map Prod.fst).map (Ribbon.mapPerm σ) := by
      simp [ChainItem.mapPerm_eq, List.map_map, Function.comp_def]
    rw [hmap, properVertsWith_mapPerm]
  have hpv2 : properVertsWith (y.1.2.mapPerm σ).toRibbon ((y.2.mapPerm σ).1.1.map Prod.snd) =
      properVertsWith y.1.2.toRibbon (y.2.1.1.map Prod.snd) := by
    rw [AugRibbon.mapPerm_toRibbon]
    have hmap : (y.2.mapPerm σ).1.1.map Prod.snd =
        (y.2.1.1.map Prod.snd).map (Ribbon.mapPerm σ) := by
      simp [ChainItem.mapPerm_eq, List.map_map, Function.comp_def]
    rw [hmap, properVertsWith_mapPerm]
  have hmatch : (match (y.2.mapPerm σ).1.1 with
        | [] => False
        | _ :: rest₀ => (rest₀, (y.2.mapPerm σ).1.2) ∈ sparseValidMidIntChainsSk n d D_V C j) ↔
      (match y.2.1.1 with
        | [] => False
        | _ :: rest₀ => (rest₀, y.2.1.2) ∈ sparseValidMidIntChainsSk n d D_V C j) := by
    cases hps : y.2.1.1 with
    | nil => simp [ChainItem.mapPerm_eq, hps]
    | cons q rest₀ =>
      simp only [ChainItem.mapPerm_eq, hps, List.map_cons]
      exact mem_sparseValidMidIntChainsSk_mapPerm σ rest₀ y.2.1.2
  simp only [validStepItemsL, stepMapPerm, Finset.mem_filter, Finset.mem_product,
    mem_augLeftSet_mapPerm, hsp9, mem_validChainItems_mapPerm, hmatch, hpc, hpv1, hpv2]

/-- `validStepItemsR` is invariant under `stepMapPerm`. -/
theorem mem_validStepItemsR_mapPerm {n d D_V C j : ℕ} (σ : Equiv.Perm (Fin n)) (y : StepItem n) :
    stepMapPerm σ y ∈ validStepItemsR n d D_V C j ↔ y ∈ validStepItemsR n d D_V C j := by
  classical
  have hm : (match (stepMapPerm σ y).2.1.1 with
        | [] => False
        | (G₀, _) :: _ => G₀.midEdges.card ≤ G₀.V.card + C * d) ↔
      (match y.2.1.1 with
        | [] => False
        | (G₀, _) :: _ => G₀.midEdges.card ≤ G₀.V.card + C * d) := by
    cases hps : y.2.1.1 with
    | nil => simp [stepMapPerm, ChainItem.mapPerm_eq, hps]
    | cons q rest₀ =>
      rcases q with ⟨G₀, G'₀⟩
      simp only [stepMapPerm, ChainItem.mapPerm_eq, hps, List.map_cons, Ribbon.mapPerm_midEdges,
        Finset.card_map]
      simp
  simp only [validStepItemsR, Finset.mem_filter, mem_validStepItemsL_mapPerm, hm]

/-- Conditioned weight on `validStepItemsL` (left-excess branch). -/
noncomputable def stepWeightL (n d D_V C : ℕ) (k p : ℝ) (y : StepItem n) : ℝ :=
  match y.2.1.1 with
  | [] => 0
  | (G₀, G'₀) :: rest₀ =>
      let Tk := chainRibbon rest₀ y.2.1.2
      let IL := leftIntersectVerts G₀ Tk G'₀
      let IR := rightIntersectVerts G₀ Tk G'₀
      leftCondWeight n d D_V k p y.1.1 *
        leftCondWeight n d D_V k p y.1.2 *
        midIntExcessCondWeight n d D_V C IL k p (augLeftOfMid G₀) *
        midIntStepCondWeight n d D_V (D_V ^ 2) IR k p (augLeftOfMid G'₀) *
        chainCondWeight n d D_V C k p rest₀ y.2.1.2 y.2.2

/-- Conditioned weight on `validStepItemsR` (right-excess branch). -/
noncomputable def stepWeightR (n d D_V C : ℕ) (k p : ℝ) (y : StepItem n) : ℝ :=
  match y.2.1.1 with
  | [] => 0
  | (G₀, G'₀) :: rest₀ =>
      let Tk := chainRibbon rest₀ y.2.1.2
      let IL := leftIntersectVerts G₀ Tk G'₀
      let IR := rightIntersectVerts G₀ Tk G'₀
      leftCondWeight n d D_V k p y.1.1 *
        leftCondWeight n d D_V k p y.1.2 *
        midIntStepCondWeight n d D_V C IL k p (augLeftOfMid G₀) *
        midIntExcessCondWeight n d D_V C IR k p (augLeftOfMid G'₀) *
        chainCondWeight n d D_V C k p rest₀ y.2.1.2 y.2.2

/-- Evaluation of `stepWeightL` when `y.2.1.1 = (G₀, G'₀) :: rest₀`. -/
theorem stepWeightL_cons {n d D_V C : ℕ} {k p : ℝ} {y : StepItem n}
    {G₀ G'₀ : Ribbon n} {rest₀ : List (Ribbon n × Ribbon n)}
    (hps : y.2.1.1 = (G₀, G'₀) :: rest₀) :
    stepWeightL n d D_V C k p y =
      leftCondWeight n d D_V k p y.1.1 *
        leftCondWeight n d D_V k p y.1.2 *
        midIntExcessCondWeight n d D_V C
          (leftIntersectVerts G₀ (chainRibbon rest₀ y.2.1.2) G'₀) k p (augLeftOfMid G₀) *
        midIntStepCondWeight n d D_V (D_V ^ 2)
          (rightIntersectVerts G₀ (chainRibbon rest₀ y.2.1.2) G'₀) k p (augLeftOfMid G'₀) *
        chainCondWeight n d D_V C k p rest₀ y.2.1.2 y.2.2 := by
  unfold stepWeightL; rw [hps]

/-- Evaluation of `stepWeightR` when `y.2.1.1 = (G₀, G'₀) :: rest₀`. -/
theorem stepWeightR_cons {n d D_V C : ℕ} {k p : ℝ} {y : StepItem n}
    {G₀ G'₀ : Ribbon n} {rest₀ : List (Ribbon n × Ribbon n)}
    (hps : y.2.1.1 = (G₀, G'₀) :: rest₀) :
    stepWeightR n d D_V C k p y =
      leftCondWeight n d D_V k p y.1.1 *
        leftCondWeight n d D_V k p y.1.2 *
        midIntStepCondWeight n d D_V C
          (leftIntersectVerts G₀ (chainRibbon rest₀ y.2.1.2) G'₀) k p (augLeftOfMid G₀) *
        midIntExcessCondWeight n d D_V C
          (rightIntersectVerts G₀ (chainRibbon rest₀ y.2.1.2) G'₀) k p (augLeftOfMid G'₀) *
        chainCondWeight n d D_V C k p rest₀ y.2.1.2 y.2.2 := by
  unfold stepWeightR; rw [hps]

/-- `stepWeightL` is invariant under `stepMapPerm`. -/
theorem stepWeightL_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n)) (k p : ℝ) (y : StepItem n) :
    stepWeightL n d D_V C k p (stepMapPerm σ y) = stepWeightL n d D_V C k p y := by
  unfold stepWeightL
  cases hps : y.2.1.1 with
  | nil => simp [stepMapPerm, ChainItem.mapPerm_eq, hps]
  | cons q rest₀ =>
    rcases q with ⟨G₀, G'₀⟩
    simp only [stepMapPerm, ChainItem.mapPerm_eq, hps, List.map_cons]
    have hTk := chainRibbon_mapPerm σ rest₀ y.2.1.2
    have hIL : leftIntersectVerts (G₀.mapPerm σ)
          (chainRibbon (rest₀.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (y.2.1.2.mapPerm σ))
          (G'₀.mapPerm σ) =
        (leftIntersectVerts G₀ (chainRibbon rest₀ y.2.1.2) G'₀).map σ.toEmbedding := by
      rw [hTk]
      simp only [leftIntersectVerts_eq, Ribbon.mapPerm_V,
        Ribbon.mapPerm_B, ← Finset.map_sdiff, ← Finset.map_union,
        ← Finset.map_inter]
    have hIR : rightIntersectVerts (G₀.mapPerm σ)
          (chainRibbon (rest₀.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (y.2.1.2.mapPerm σ))
          (G'₀.mapPerm σ) =
        (rightIntersectVerts G₀ (chainRibbon rest₀ y.2.1.2) G'₀).map σ.toEmbedding := by
      rw [hTk]
      simp only [rightIntersectVerts_eq, Ribbon.mapPerm_V,
        Ribbon.mapPerm_B, ← Finset.map_sdiff, ← Finset.map_union,
        ← Finset.map_inter]
    rw [hIL, hIR, augLeftOfMid_mapPerm σ G₀, augLeftOfMid_mapPerm σ G'₀,
      leftCondWeight_mapPerm, leftCondWeight_mapPerm, midIntExcessCondWeight_mapPerm,
      midIntStepCondWeight_mapPerm, chainCondWeight_mapPerm]

/-- `stepWeightR` is invariant under `stepMapPerm`. -/
theorem stepWeightR_mapPerm {n d D_V C : ℕ} (σ : Equiv.Perm (Fin n)) (k p : ℝ) (y : StepItem n) :
    stepWeightR n d D_V C k p (stepMapPerm σ y) = stepWeightR n d D_V C k p y := by
  unfold stepWeightR
  cases hps : y.2.1.1 with
  | nil => simp [stepMapPerm, ChainItem.mapPerm_eq, hps]
  | cons q rest₀ =>
    rcases q with ⟨G₀, G'₀⟩
    simp only [stepMapPerm, ChainItem.mapPerm_eq, hps, List.map_cons]
    have hTk := chainRibbon_mapPerm σ rest₀ y.2.1.2
    have hIL : leftIntersectVerts (G₀.mapPerm σ)
          (chainRibbon (rest₀.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (y.2.1.2.mapPerm σ))
          (G'₀.mapPerm σ) =
        (leftIntersectVerts G₀ (chainRibbon rest₀ y.2.1.2) G'₀).map σ.toEmbedding := by
      rw [hTk]
      simp only [leftIntersectVerts_eq, Ribbon.mapPerm_V,
        Ribbon.mapPerm_B, ← Finset.map_sdiff, ← Finset.map_union,
        ← Finset.map_inter]
    have hIR : rightIntersectVerts (G₀.mapPerm σ)
          (chainRibbon (rest₀.map fun q ↦ (q.1.mapPerm σ, q.2.mapPerm σ)) (y.2.1.2.mapPerm σ))
          (G'₀.mapPerm σ) =
        (rightIntersectVerts G₀ (chainRibbon rest₀ y.2.1.2) G'₀).map σ.toEmbedding := by
      rw [hTk]
      simp only [rightIntersectVerts_eq, Ribbon.mapPerm_V,
        Ribbon.mapPerm_B, ← Finset.map_sdiff, ← Finset.map_union,
        ← Finset.map_inter]
    rw [hIL, hIR, augLeftOfMid_mapPerm σ G₀, augLeftOfMid_mapPerm σ G'₀,
      leftCondWeight_mapPerm, leftCondWeight_mapPerm, midIntStepCondWeight_mapPerm,
      midIntExcessCondWeight_mapPerm, chainCondWeight_mapPerm]

/-- Sparse conditioned left-excess branch of `augTEdgeStep`. -/
@[expose] noncomputable def sparseAugTEdgeStepL (n d D_V C j : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ y ∈ validStepItemsL n d D_V C j,
    stepWeightL n d D_V C k p y • (stepComp y).subMatrix d p ω

/-- Sparse conditioned right-excess branch of `augTEdgeStep`. -/
@[expose] noncomputable def sparseAugTEdgeStepR (n d D_V C j : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ y ∈ validStepItemsR n d D_V C j,
    stepWeightR n d D_V C k p y • (stepComp y).subMatrix d p ω

/-- Helper: 5-factor matrix product distributivity for a fixed `vab` fiber. -/
private lemma five_mat_sum_mul {n d : ℕ}
    (sL sL' sG sG' : Finset (AugRibbon n))
    (sC : Finset (List (Ribbon n × Ribbon n) × Ribbon n))
    (wL wL' wG wG' : AugRibbon n → ℝ)
    (fC : (List (Ribbon n × Ribbon n) × Ribbon n) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (p : ℝ) (ω : NonDiagEdge n → Bool) :
    ∑ x ∈ (((sL ×ˢ sL') ×ˢ (sG ×ˢ sG')) ×ˢ sC),
        (wL x.1.1.1 • x.1.1.1.subMatrix d p ω) *
        ((wG x.1.2.1 • x.1.2.1.subMatrix d p ω) * fC x.2 *
          (wG' x.1.2.2 • x.1.2.2.subMatrix d p ω)ᵀ) *
        (wL' x.1.1.2 • x.1.1.2.subMatrix d p ω)ᵀ =
      (∑ L ∈ sL, wL L • L.subMatrix d p ω) *
      ((∑ G ∈ sG, wG G • G.subMatrix d p ω) * (∑ c ∈ sC, fC c) *
        (∑ G' ∈ sG', wG' G' • G'.subMatrix d p ω)ᵀ) *
      (∑ L' ∈ sL', wL' L' • L'.subMatrix d p ω)ᵀ := by
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
  simp_rw [Finset.sum_product]
  symm
  rw [Matrix.transpose_sum, Matrix.transpose_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  have h1 : ((wL L • L.subMatrix d p ω) *
        ((∑ G ∈ sG, wG G • G.subMatrix d p ω) * (∑ c ∈ sC, fC c) *
          ∑ G' ∈ sG', (wG' G' • G'.subMatrix d p ω)ᵀ)) *
      ∑ L' ∈ sL', (wL' L' • L'.subMatrix d p ω)ᵀ =
      ∑ L' ∈ sL', ((wL L • L.subMatrix d p ω) *
        ((∑ G ∈ sG, wG G • G.subMatrix d p ω) * (∑ c ∈ sC, fC c) *
          ∑ G' ∈ sG', (wG' G' • G'.subMatrix d p ω)ᵀ)) *
        (wL' L' • L'.subMatrix d p ω)ᵀ := Finset.mul_sum ..
  rw [h1]
  refine Finset.sum_congr rfl fun L' _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  have h2 : (wG G • G.subMatrix d p ω) * (∑ c ∈ sC, fC c) =
      ∑ c ∈ sC, (wG G • G.subMatrix d p ω) * fC c := Finset.mul_sum ..
  rw [h2, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun G' _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]

/-- Helper: `chainRibbon`'s `vab` depends only on `chainVAB`. -/
private lemma chainRibbon_vab_of_chainVAB {n : ℕ} :
    ∀ (ps₁ ps₂ : List (Ribbon n × Ribbon n)) (T₁ T₂ : Ribbon n),
      chainVAB ps₁ T₁ = chainVAB ps₂ T₂ →
      (chainRibbon ps₁ T₁).vab = (chainRibbon ps₂ T₂).vab
  | [], [], _, _, h => congrArg Prod.snd h
  | [], _ :: _, _, _, h => by have := congrArg Prod.fst h; simp [chainVAB_eq] at this
  | _ :: _, [], _, _, h => by have := congrArg Prod.fst h; simp [chainVAB_eq] at this
  | (G₁, G'₁) :: r₁, (G₂, G'₂) :: r₂, T₁, T₂, h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [chainVAB_eq, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h1
      have hsub := chainRibbon_vab_of_chainVAB r₁ r₂ T₁ T₂ (Prod.ext h1.2 h2)
      have hV1 : G₁.V = G₂.V := congrArg Prod.fst h1.1.1
      have hA1 : G₁.A = G₂.A := congrArg (fun x ↦ x.2.1) h1.1.1
      have hV2 : G'₁.V = G'₂.V := congrArg Prod.fst h1.1.2
      have hA2 : G'₁.A = G'₂.A := congrArg (fun x ↦ x.2.1) h1.1.2
      have hVT : (chainRibbon r₁ T₁).V = (chainRibbon r₂ T₂).V := congrArg Prod.fst hsub
      simp only [chainRibbon_cons_V, chainRibbon_cons_A, chainRibbon_cons_B, Ribbon.vab_eq,
        hV1, hA1, hV2, hA2, hVT]

/-- Helper: `properVertsWith` depends only on `Ribbon.vab` of the head and tail. -/
private lemma properVertsWith_of_vab {n : ℕ} :
    ∀ (xs : List (Ribbon n)) (x y : Ribbon n) (ys : List (Ribbon n)),
      x.vab = y.vab → xs.map Ribbon.vab = ys.map Ribbon.vab →
      properVertsWith x xs = properVertsWith y ys
  | [], x, y, [], hxy, _ => by
      have hV : x.V = y.V := congrArg Prod.fst hxy
      simp [hV]
  | [], _, _, _ :: _, _, h => by simp at h
  | _ :: _, _, _, [], _, h => by simp at h
  | x' :: xs', x, y, y' :: ys', hxy, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      have hV : x.V = y.V := congrArg Prod.fst hxy
      have hB : x.B = y.B := congrArg (fun z ↦ z.2.2) hxy
      simp only [properVertsWith_cons, hV, hB,
        properVertsWith_of_vab xs' x' y' ys' h.1 h.2]

/-- Helper: `augLeftOfMid` is injective on `Ribbon n`. -/
private lemma augLeftOfMid_inj {n : ℕ} {L₁ L₂ : Ribbon n}
    (h : augLeftOfMid L₁ = augLeftOfMid L₂) : L₁ = L₂ :=
  congrArg AugRibbon.toRibbon h

/-- Helper: `validMidIntChainsSk n d D_V C j ⊆ validMidIntChainsSk n d D_V (D_V ^ 2) j` for
`1 ≤ d`. -/
theorem validMidIntChainsSk_subset_sq {n d D_V C : ℕ} (hd : 1 ≤ d) :
    ∀ {j : ℕ} {ps : List (Ribbon n × Ribbon n)} {T₀ : Ribbon n},
      IsValidMidIntChainSk n d D_V C j ps T₀ →
      IsValidMidIntChainSk n d D_V (D_V ^ 2) j ps T₀
  | 0, _, T₀, ⟨rfl, hT₀, _⟩ => by
      classical
      have hTV : T₀.V.card ≤ D_V := (mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀).1).2.2.2
      have h1 := properRibbon_midEdges_le_sq hTV
      have h2 : D_V ^ 2 ≤ D_V ^ 2 * d := Nat.le_mul_of_pos_right _ hd
      exact ⟨rfl, hT₀, by omega⟩
  | j + 1, _, T₀, ⟨G₀, G'₀, rest₀, rfl, hrest, hG₀, hG'₀, hmid, hV1, hV2, _, _⟩ => by
      classical
      have hGV : G₀.V.card ≤ D_V :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG₀).1).1).2.2.2
      have hG'V : G'₀.V.card ≤ D_V :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG'₀).1).1).2.2.2
      have h1 := properRibbon_midEdges_le_sq hGV
      have h2 := properRibbon_midEdges_le_sq hG'V
      have h3 : D_V ^ 2 ≤ D_V ^ 2 * d := Nat.le_mul_of_pos_right _ hd
      exact ⟨G₀, G'₀, rest₀, rfl, validMidIntChainsSk_subset_sq hd hrest, hG₀, hG'₀, hmid,
        hV1, hV2, by omega, by omega⟩

/-- Helper: re-index `spItems` (summing over `U_T` inside `sparseAugChainMat`) to the 5-tuple
set `spTuples`. -/
private lemma step_spItems_eq_spTuples {n d D_V C j capG capG' : ℕ} {k p : ℝ} (hd : 1 ≤ d)
    (ω : NonDiagEdge n → Bool) (wG wG' : Finset (Fin n) → AugRibbon n → ℝ)
    (hcapG_le : capG ≤ D_V ^ 2) (hcapG'_le : capG' ≤ D_V ^ 2) :
    let lefts := validLeftMidSkeletons n d D_V
    let spItems := @Finset.filter _ (fun y : StepItem n ↦
      match y.2.1.1 with
      | [] => False
      | (G₀, G'₀) :: _ =>
          G₀.midEdges.card ≤ G₀.V.card + capG * d ∧ G'₀.midEdges.card ≤ G'₀.V.card + capG' * d)
      (Classical.decPred _) (validStepItemsL n d D_V C j)
    let spTuples := @Finset.filter _ (fun x₀ : ((Ribbon n × Ribbon n) × (Ribbon n × Ribbon n)) ×
        (List (Ribbon n × Ribbon n) × Ribbon n) ↦
      IsMiddleIntersectionRibbon x₀.1.2.1 (chainRibbon x₀.2.1 x₀.2.2) x₀.1.2.2 ∧
      IsProperlyComposableTriple x₀.1.1.1 (chainRibbon ((x₀.1.2.1, x₀.1.2.2) :: x₀.2.1) x₀.2.2)
        x₀.1.1.2 ∧
      properVertsWith x₀.1.1.1 (x₀.1.2.1 :: x₀.2.1.map Prod.fst) ≤ D_V ∧
      properVertsWith x₀.1.1.2 (x₀.1.2.2 :: x₀.2.1.map Prod.snd) ≤ D_V)
      (Classical.decPred _)
      (((@Finset.filter _ (fun L : Ribbon n ↦ (augLeftOfMid L).IsSparse 9)
            (Classical.decPred _) lefts ×ˢ
          @Finset.filter _ (fun L' : Ribbon n ↦ (augLeftOfMid L').IsSparse 9)
            (Classical.decPred _) lefts) ×ˢ
        (@Finset.filter _ (fun G : Ribbon n ↦
            (augLeftOfMid G).IsSparse 10 ∧ G.midEdges.card ≤ G.V.card + capG * d)
            (Classical.decPred _) lefts ×ˢ
          @Finset.filter _ (fun G' : Ribbon n ↦
            (augLeftOfMid G').IsSparse 10 ∧ G'.midEdges.card ≤ G'.V.card + capG' * d)
            (Classical.decPred _) lefts)) ×ˢ
        sparseValidMidIntChainsSk n d D_V C j)
    ∑ y ∈ spItems,
        (match y.2.1.1 with
          | [] => (0 : ℝ)
          | (G₀, G'₀) :: rest₀ =>
              let Tk := chainRibbon rest₀ y.2.1.2
              leftCondWeight n d D_V k p y.1.1 * leftCondWeight n d D_V k p y.1.2 *
                wG (leftIntersectVerts G₀ Tk G'₀) (augLeftOfMid G₀) *
                wG' (rightIntersectVerts G₀ Tk G'₀) (augLeftOfMid G'₀) *
                chainCondWeight n d D_V C k p rest₀ y.2.1.2 y.2.2) •
          (stepComp y).subMatrix d p ω =
      ∑ x₀ ∈ spTuples,
        (leftCondWeight n d D_V k p (augLeftOfMid x₀.1.1.1) •
            (augLeftOfMid x₀.1.1.1).subMatrix d p ω) *
          ((wG (leftIntersectVerts x₀.1.2.1 (chainRibbon x₀.2.1 x₀.2.2) x₀.1.2.2)
              (augLeftOfMid x₀.1.2.1) • (augLeftOfMid x₀.1.2.1).subMatrix d p ω) *
            sparseAugChainMat n d D_V C k p ω x₀.2.1 x₀.2.2 *
            (wG' (rightIntersectVerts x₀.1.2.1 (chainRibbon x₀.2.1 x₀.2.2) x₀.1.2.2)
              (augLeftOfMid x₀.1.2.2) • (augLeftOfMid x₀.1.2.2).subMatrix d p ω)ᵀ) *
          (leftCondWeight n d D_V k p (augLeftOfMid x₀.1.1.2) •
            (augLeftOfMid x₀.1.1.2).subMatrix d p ω)ᵀ := by
  classical
  intro lefts spItems spTuples
  let proj : StepItem n → ((Ribbon n × Ribbon n) × (Ribbon n × Ribbon n)) ×
      (List (Ribbon n × Ribbon n) × Ribbon n) := fun y ↦
    match y.2.1.1 with
    | [] => (((y.1.1.toRibbon, y.1.2.toRibbon), (y.1.1.toRibbon, y.1.2.toRibbon)), ([], y.2.1.2))
    | (G₀, G'₀) :: rest₀ => (((y.1.1.toRibbon, y.1.2.toRibbon), (G₀, G'₀)), (rest₀, y.2.1.2))
  have hmaps : ∀ y ∈ spItems, proj y ∈ spTuples := by
    intro y hy
    obtain ⟨hyL, hcap⟩ := Finset.mem_filter.mp hy
    obtain ⟨hL, hLsp, hL', hL'sp, hch, ⟨G₀, G'₀, rest₀, hps, hrestSp⟩, hpc, hpv1, hpv2⟩ :=
      validStepItemsL_props hyL
    obtain ⟨L₀, hL₀, hLeq⟩ := Finset.mem_image.mp hL
    obtain ⟨L'₀, hL'₀, hL'eq⟩ := Finset.mem_image.mp hL'
    obtain ⟨hval, hspAll, hU, _⟩ := mem_validChainItems.mp hch
    rw [hps] at hval hspAll hcap hpc hpv1 hpv2
    obtain ⟨_, _, _, hEq', _, hG₀, hG'₀, hmid, _, _, _, _⟩ := hval
    rcases List.cons.inj hEq' with ⟨hpair, hrestEq⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    subst hrestEq
    have hGsp := hspAll (G₀, G'₀) (List.mem_cons_self ..)
    have hT₀sk := (isValidMidIntChainSk_pieces (mem_validMidIntChainsSk.mp
      (Finset.mem_filter.mp hrestSp).1)).1
    have hsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
    have hvab := augChainOfSk_vab ((G₀, G'₀) :: rest₀) (congrArg Ribbon.V hsk)
      (congrArg Ribbon.A hsk) (congrArg Ribbon.B hsk)
    have hpc0 : IsProperlyComposableTriple L₀
        (chainRibbon ((G₀, G'₀) :: rest₀) y.2.1.2) L'₀ := by
      rw [← hLeq, ← hL'eq] at hpc
      simpa only [isProperlyComposableTriple_eq, leftIntersectVerts_eq, rightIntersectVerts_eq,
        AugRibbon.toRibbon_V, AugRibbon.toRibbon_E, AugRibbon.toRibbon_A, AugRibbon.toRibbon_B,
          augLeftOfMid_V, augLeftOfMid_A, augLeftOfMid_B, augLeftOfMid_E, augLeftOfMid_F_miss,
          augLeftOfMid_Q_quasi, hvab.1, hvab.2.1, hvab.2.2] using hpc
    have h1r : y.1.1.toRibbon = L₀ := by rw [← hLeq]; rfl
    have h2r : y.1.2.toRibbon = L'₀ := by rw [← hL'eq]; rfl
    simp only [proj, hps, h1r, h2r, spTuples, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨⟨⟨hL₀, hLeq ▸ hLsp⟩, ⟨hL'₀, hL'eq ▸ hL'sp⟩⟩,
      ⟨⟨hG₀, hGsp.1, hcap.1⟩, ⟨hG'₀, hGsp.2, hcap.2⟩⟩⟩, hrestSp⟩,
      hmid, hpc0, by simpa [h1r] using hpv1, by simpa [h2r] using hpv2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨⟨⟨L₀, L'₀⟩, ⟨G₀, G'₀⟩⟩, ⟨rest₀, T₀⟩⟩ hx₀ ↦ ?_
  obtain ⟨hprod, hmid, hpc0, hpv1, hpv2⟩ :=
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx₀
  obtain ⟨h4, hrestSp⟩ := Finset.mem_product.mp hprod
  obtain ⟨hLL', hGG'⟩ := Finset.mem_product.mp h4
  obtain ⟨hL₀f, hL'₀f⟩ := Finset.mem_product.mp hLL'
  obtain ⟨hG₀f, hG'₀f⟩ := Finset.mem_product.mp hGG'
  obtain ⟨hL₀, hL₀sp⟩ := Finset.mem_filter.mp hL₀f
  obtain ⟨hL'₀, hL'₀sp⟩ := Finset.mem_filter.mp hL'₀f
  obtain ⟨hG₀, hG₀sp, hG₀cap⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hG₀f
  obtain ⟨hG'₀, hG'₀sp, hG'₀cap⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hG'₀f
  obtain ⟨hrestValM, hrestSpAll⟩ := Finset.mem_filter.mp hrestSp
  have hrestVal := mem_validMidIntChainsSk.mp hrestValM
  have hT₀sk := (isValidMidIntChainSk_pieces hrestVal).1
  have hfib : spItems.filter (fun y ↦ proj y = (((L₀, L'₀), (G₀, G'₀)), (rest₀, T₀))) =
      ((permMiddleOfMidSet T₀).filter (AugRibbon.IsSparse 10)).image fun U ↦
        ((augLeftOfMid L₀, augLeftOfMid L'₀), (((G₀, G'₀) :: rest₀, T₀), U)) := by
    ext ⟨⟨UL, UL'⟩, ⟨⟨ps, T₁⟩, U⟩⟩
    simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hy, hpr⟩
      obtain ⟨hyL, _⟩ := Finset.mem_filter.mp hy
      obtain ⟨hL, _, hL', _, hch, ⟨G₁, G'₁, r₁, hps, _⟩, _, _, _⟩ := validStepItemsL_props hyL
      have hps' : ps = (G₁, G'₁) :: r₁ := hps
      subst hps'
      simp only [proj, Prod.mk.injEq] at hpr
      rcases hpr with ⟨⟨⟨he1, he2⟩, ⟨he3, he4⟩⟩, he5, he6⟩
      subst he3; subst he4; subst he5; subst he6
      obtain ⟨L₁, _, hL1eq⟩ := Finset.mem_image.mp hL
      obtain ⟨L'₁, _, hL'1eq⟩ := Finset.mem_image.mp hL'
      dsimp only at hL1eq hL'1eq
      have hL1 : L₁ = L₀ := by rw [← he1, ← hL1eq]; rfl
      have hL'1 : L'₁ = L'₀ := by rw [← he2, ← hL'1eq]; rfl
      subst hL1; subst hL'1
      obtain ⟨_, _, hU, hUsp⟩ := mem_validChainItems.mp hch
      exact ⟨U, ⟨hU, hUsp⟩, ⟨hL1eq, hL'1eq⟩, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨U, ⟨hU, hUsp⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      have hsk := (mem_permMiddleOfMidSet_props hT₀sk hU).2.1
      have hvab := augChainOfSk_vab ((G₀, G'₀) :: rest₀) (congrArg Ribbon.V hsk)
        (congrArg Ribbon.A hsk) (congrArg Ribbon.B hsk)
      have hpcU : IsProperlyComposableTriple (augLeftOfMid L₀).toRibbon
          (augChainOfSk ((G₀, G'₀) :: rest₀) U).toRibbon (augLeftOfMid L'₀).toRibbon := by
        simpa only [isProperlyComposableTriple_eq, leftIntersectVerts_eq, rightIntersectVerts_eq,
          AugRibbon.toRibbon_V, AugRibbon.toRibbon_E, AugRibbon.toRibbon_A, AugRibbon.toRibbon_B,
            augLeftOfMid_V, augLeftOfMid_A, augLeftOfMid_B, augLeftOfMid_E, augLeftOfMid_F_miss,
            augLeftOfMid_Q_quasi, hvab.1, hvab.2.1, hvab.2.2] using hpc0
      have hpv_le : properVertsList (G₀ :: rest₀.map Prod.fst) ≤ D_V ∧
          properVertsList (G'₀ :: rest₀.map Prod.snd) ≤ D_V := by
        simp only [properVertsWith_cons,
          properVertsList_cons] at hpv1 hpv2 ⊢; omega
      have hG₀cap2 : G₀.midEdges.card ≤ G₀.V.card + D_V ^ 2 * d :=
        hG₀cap.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hcapG_le) _)
      have hG'₀cap2 : G'₀.midEdges.card ≤ G'₀.V.card + D_V ^ 2 * d :=
        hG'₀cap.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hcapG'_le) _)
      have hchVal : IsValidMidIntChainSk n d D_V (D_V ^ 2) (j + 1) ((G₀, G'₀) :: rest₀) T₀ :=
        ⟨G₀, G'₀, rest₀, rfl, validMidIntChainsSk_subset_sq hd hrestVal, hG₀, hG'₀, hmid,
          hpv_le.1, hpv_le.2, hG₀cap2, hG'₀cap2⟩
      have hspAll' : ∀ q ∈ (G₀, G'₀) :: rest₀,
          (augLeftOfMid q.1).IsSparse 10 ∧ (augLeftOfMid q.2).IsSparse 10 := fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hG₀sp, hG'₀sp⟩
        · exact hrestSpAll q hq'
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hL₀, hL₀sp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hL'₀, hL'₀sp⟩⟩,
          Finset.mem_filter.mpr ⟨mem_validChainItems.mpr ⟨hchVal, hspAll', hU, hUsp⟩, hrestSp⟩⟩,
        hpcU, hpv1, hpv2⟩, hG₀cap, hG'₀cap⟩, rfl⟩
  rw [hfib, Finset.sum_image (by intro a _ b _ h; simpa using h)]
  rw [sparseAugChainMat_eq_sum_augChain k p ω hrestVal]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hsk := (mem_permMiddleOfMidSet_props hT₀sk (Finset.mem_filter.mp hU).1).2.1
  have hvab0 := augChainOfSk_vab rest₀ (congrArg Ribbon.V hsk) (congrArg Ribbon.A hsk)
    (congrArg Ribbon.B hsk)
  have hvab1 := augChainOfSk_vab ((G₀, G'₀) :: rest₀) (congrArg Ribbon.V hsk)
    (congrArg Ribbon.A hsk) (congrArg Ribbon.B hsk)
  have hGB : G₀.B.card ≤ d :=
    (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG₀).1).1).2.2.1
  have hG'B : G'₀.B.card ≤ d :=
    (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG'₀).1).1).2.2.1
  have hLB : L₀.B.card ≤ d :=
    (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.2.1
  have hL'B : L'₀.B.card ≤ d :=
    (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL'₀).1).1).2.2.1
  have hinner : (augLeftOfMid G₀).subMatrix d p ω * (augChainOfSk rest₀ U).subMatrix d p ω *
      ((augLeftOfMid G'₀).subMatrix d p ω)ᵀ =
      (augChainOfSk ((G₀, G'₀) :: rest₀) U).subMatrix d p ω := by
    have h1 : (augLeftOfMid G₀).B = (augChainOfSk rest₀ U).A := hmid.2.2.1.trans hvab0.2.1.symm
    have h2 : (augChainOfSk rest₀ U).B = (augLeftOfMid G'₀).B := hvab0.2.2.trans hmid.2.2.2.1
    rw [AugRibbon.subMatrix_transpose,
      AugRibbon.subMatrix_mul d p (augLeftOfMid G₀) (augChainOfSk rest₀ U) h1 hGB ω,
      AugRibbon.subMatrix_mul d p ((augLeftOfMid G₀).comp (augChainOfSk rest₀ U) h1)
        (augLeftOfMid G'₀).transpose h2 (h2.symm ▸ hG'B) ω]
    rfl
  have houter : (augLeftOfMid L₀).subMatrix d p ω *
      (augChainOfSk ((G₀, G'₀) :: rest₀) U).subMatrix d p ω *
      ((augLeftOfMid L'₀).subMatrix d p ω)ᵀ =
      (stepComp ((augLeftOfMid L₀, augLeftOfMid L'₀), (((G₀, G'₀) :: rest₀, T₀), U))).subMatrix
        d p ω := by
    have h1 : (augLeftOfMid L₀).B = (augChainOfSk ((G₀, G'₀) :: rest₀) U).A :=
      hpc0.1.trans hvab1.2.1.symm
    have h2 : (augChainOfSk ((G₀, G'₀) :: rest₀) U).B = (augLeftOfMid L'₀).B :=
      hvab1.2.2.trans hpc0.2.1
    exact stepComp_subMatrix
      (y := ((augLeftOfMid L₀, augLeftOfMid L'₀), (((G₀, G'₀) :: rest₀, T₀), U)))
      p ω h1 h2 hLB (h2.symm ▸ hL'B)
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, smul_smul]
  rw [hinner, houter]; congr 1; ring

/-- Helper: conditioning identity for a single branch (either `badL` or `badR`) of `augTEdgeStep`.
Parameterized by the `G₀`-set constructor `S_G`, `G'₀`-set constructor `S_G'`, their sparse
ambient caps `capG, capG'`, weights `wG, wG'`, and fiberwise conditioning proofs. -/
private lemma step_branch_eq_sparse {n d D_V C j capG capG' : ℕ} {k p : ℝ} (hd : 1 ≤ d)
    (hp0 : 0 < p) (hp1 : p < 1) {ω : NonDiagEdge n → Bool}
    (hsparse : IsLocallySparse D_V 7 ω)
    (P_G P_G' : Ribbon n → Prop)
    (S_G S_G' : Finset (Fin n) → Finset (AugRibbon n))
    (wG wG' : Finset (Fin n) → AugRibbon n → ℝ)
    (hcapG_le : capG ≤ D_V ^ 2) (hcapG'_le : capG' ≤ D_V ^ 2)
    (hSG_mem : ∀ I_L U, U ∈ S_G I_L → ∃ G, augLeftOfMid G = U)
    (hSG'_mem : ∀ I_R U, U ∈ S_G' I_R → ∃ G', augLeftOfMid G' = U)
    (hSG_iff : ∀ I_L (G : Ribbon n),
      augLeftOfMid G ∈ S_G I_L ↔
        G ∈ validLeftMidSkeletons n d D_V ∧ IsMinVertexSep G.simpleGraph G.A (G.B ∪ I_L) G.A ∧
        P_G G)
    (hSG'_iff : ∀ I_R (G' : Ribbon n),
      augLeftOfMid G' ∈ S_G' I_R ↔
        G' ∈ validLeftMidSkeletons n d D_V ∧
        IsMinVertexSep G'.simpleGraph G'.A (G'.B ∪ I_R) G'.A ∧ P_G' G')
    (hSG_cond : ∀ I_L v,
      ∑ U ∈ (S_G I_L).filter (fun U ↦ U.vab = v), stdWeight k p U • U.subMatrix d p ω =
        ∑ U ∈ (@Finset.filter _ (AugRibbon.IsSparse 10) (Classical.decPred _)
              (augMidIntSet n d D_V capG I_L)).filter
            (fun U ↦ U.vab = v), wG I_L U • U.subMatrix d p ω)
    (hSG'_cond : ∀ I_R v,
      ∑ U ∈ (S_G' I_R).filter (fun U ↦ U.vab = v), stdWeight k p U • U.subMatrix d p ω =
        ∑ U ∈ (@Finset.filter _ (AugRibbon.IsSparse 10) (Classical.decPred _)
              (augMidIntSet n d D_V capG' I_R)).filter
            (fun U ↦ U.vab = v), wG' I_R U • U.subMatrix d p ω) :
    let lefts := validLeftMidSkeletons n d D_V
    let chains := validMidIntChainsSk n d D_V C j
    let rawBad := @Finset.filter _ (fun x₀ : ((Ribbon n × Ribbon n) × (Ribbon n × Ribbon n)) ×
        (List (Ribbon n × Ribbon n) × Ribbon n) ↦
      IsMiddleIntersectionRibbon x₀.1.2.1 (chainRibbon x₀.2.1 x₀.2.2) x₀.1.2.2 ∧
      IsProperlyComposableTriple x₀.1.1.1 (chainRibbon ((x₀.1.2.1, x₀.1.2.2) :: x₀.2.1) x₀.2.2)
        x₀.1.1.2 ∧
      properVertsWith x₀.1.1.1 (x₀.1.2.1 :: x₀.2.1.map Prod.fst) ≤ D_V ∧
      properVertsWith x₀.1.1.2 (x₀.1.2.2 :: x₀.2.1.map Prod.snd) ≤ D_V ∧
      P_G x₀.1.2.1 ∧ P_G' x₀.1.2.2)
      (Classical.decPred _) (((lefts ×ˢ lefts) ×ˢ (lefts ×ˢ lefts)) ×ˢ chains)
    let spItems := @Finset.filter _ (fun y : StepItem n ↦
      match y.2.1.1 with
      | [] => False
      | (G₀, G'₀) :: _ =>
          G₀.midEdges.card ≤ G₀.V.card + capG * d ∧ G'₀.midEdges.card ≤ G'₀.V.card + capG' * d)
      (Classical.decPred _) (validStepItemsL n d D_V C j)
    ∑ x₀ ∈ rawBad,
        ((AugRibbon.mFactor p x₀.1.1.1 * ribbonCoeff k p x₀.1.1.1) •
            (augLeftOfMid x₀.1.1.1).subMatrix d p ω) *
          augChainMat n d k p ω ((x₀.1.2.1, x₀.1.2.2) :: x₀.2.1) x₀.2.2 *
          ((AugRibbon.mFactor p x₀.1.1.2 * ribbonCoeff k p x₀.1.1.2) •
            (augLeftOfMid x₀.1.1.2).subMatrix d p ω)ᵀ =
      ∑ y ∈ spItems,
        (match y.2.1.1 with
          | [] => (0 : ℝ)
          | (G₀, G'₀) :: rest₀ =>
              let Tk := chainRibbon rest₀ y.2.1.2
              leftCondWeight n d D_V k p y.1.1 * leftCondWeight n d D_V k p y.1.2 *
                wG (leftIntersectVerts G₀ Tk G'₀) (augLeftOfMid G₀) *
                wG' (rightIntersectVerts G₀ Tk G'₀) (augLeftOfMid G'₀) *
                chainCondWeight n d D_V C k p rest₀ y.2.1.2 y.2.2) •
          (stepComp y).subMatrix d p ω := by
  classical
  intro lefts chains rawBad spItems
  rw [step_spItems_eq_spTuples hd ω wG wG' hcapG_le hcapG'_le]
  let spTuples := ((((lefts.filter fun L ↦ (augLeftOfMid L).IsSparse 9) ×ˢ
        (lefts.filter fun L' ↦ (augLeftOfMid L').IsSparse 9)) ×ˢ
      ((lefts.filter fun G ↦
          (augLeftOfMid G).IsSparse 10 ∧ G.midEdges.card ≤ G.V.card + capG * d) ×ˢ
        (lefts.filter fun G' ↦
          (augLeftOfMid G').IsSparse 10 ∧ G'.midEdges.card ≤ G'.V.card + capG' * d))) ×ˢ
      sparseValidMidIntChainsSk n d D_V C j).filter fun x₀ ↦
    IsMiddleIntersectionRibbon x₀.1.2.1 (chainRibbon x₀.2.1 x₀.2.2) x₀.1.2.2 ∧
    IsProperlyComposableTriple x₀.1.1.1 (chainRibbon ((x₀.1.2.1, x₀.1.2.2) :: x₀.2.1) x₀.2.2)
      x₀.1.1.2 ∧
    properVertsWith x₀.1.1.1 (x₀.1.2.1 :: x₀.2.1.map Prod.fst) ≤ D_V ∧
    properVertsWith x₀.1.1.2 (x₀.1.2.2 :: x₀.2.1.map Prod.snd) ≤ D_V
  refine Eq.trans ?_ (Finset.sum_congr (s₁ := spTuples) (by ext x; simp [spTuples, lefts])
    fun _ _ ↦ rfl)
  -- Now condition fiberwise over `vab` tuple `((vL, vL'), (vG, vG'), c_vab)`!
  let vab5 : ((Ribbon n × Ribbon n) × (Ribbon n × Ribbon n)) ×
      (List (Ribbon n × Ribbon n) × Ribbon n) →
      ((VAB n × VAB n) × (VAB n × VAB n)) × (List (VAB n × VAB n) × VAB n) :=
    fun x ↦ (((x.1.1.1.vab, x.1.1.2.vab), (x.1.2.1.vab, x.1.2.2.vab)), chainVAB x.2.1 x.2.2)
  let V := rawBad.image vab5 ∪ spTuples.image vab5
  rw [← Finset.sum_fiberwise_of_maps_to (g := vab5) (t := V)
      (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)),
    ← Finset.sum_fiberwise_of_maps_to (g := vab5) (t := V)
      (fun x hx ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hne : (rawBad.filter fun x ↦ vab5 x = v).Nonempty ∨
      (spTuples.filter fun x ↦ vab5 x = v).Nonempty
  · -- Pick a reference tuple `x_ref` on fiber `v` so `IL`, `IR`, `hmid`, `hpc`, `hpv1`, `hpv2`
    -- coincide across the entire fiber.
    have hex_ref : ∃ x_ref, vab5 x_ref = v ∧
        IsMiddleIntersectionRibbon x_ref.1.2.1 (chainRibbon x_ref.2.1 x_ref.2.2) x_ref.1.2.2 ∧
        IsProperlyComposableTriple x_ref.1.1.1
          (chainRibbon ((x_ref.1.2.1, x_ref.1.2.2) :: x_ref.2.1) x_ref.2.2) x_ref.1.1.2 ∧
        properVertsWith x_ref.1.1.1 (x_ref.1.2.1 :: x_ref.2.1.map Prod.fst) ≤ D_V ∧
        properVertsWith x_ref.1.1.2 (x_ref.1.2.2 :: x_ref.2.1.map Prod.snd) ≤ D_V := by
      rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
      · obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, h1, h2, h3, h4, _⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hb
        exact ⟨x, hv, h1, h2, h3, h4⟩
      · obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hb
        exact ⟨x, hv, h1, h2, h3, h4⟩
    obtain ⟨x_ref, href_v, href_mid, href_pc, href_pv1, href_pv2⟩ := hex_ref
    set IL := leftIntersectVerts x_ref.1.2.1 (chainRibbon x_ref.2.1 x_ref.2.2) x_ref.1.2.2
    set IR := rightIntersectVerts x_ref.1.2.1 (chainRibbon x_ref.2.1 x_ref.2.2) x_ref.1.2.2
    have hvab_same : ∀ x, vab5 x = v → x.1.2.1.IsLeft → x.1.2.2.IsLeft →
        leftIntersectVerts x.1.2.1 (chainRibbon x.2.1 x.2.2) x.1.2.2 = IL ∧
        rightIntersectVerts x.1.2.1 (chainRibbon x.2.1 x.2.2) x.1.2.2 = IR ∧
        (IsMiddleIntersectionRibbon x.1.2.1 (chainRibbon x.2.1 x.2.2) x.1.2.2 ↔
          IsMinVertexSep x.1.2.1.simpleGraph x.1.2.1.A (x.1.2.1.B ∪ IL) x.1.2.1.A ∧
          IsMinVertexSep x.1.2.2.simpleGraph x.1.2.2.A (x.1.2.2.B ∪ IR) x.1.2.2.A) ∧
        IsProperlyComposableTriple x.1.1.1 (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2)
          x.1.1.2 ∧
        properVertsWith x.1.1.1 (x.1.2.1 :: x.2.1.map Prod.fst) ≤ D_V ∧
        properVertsWith x.1.1.2 (x.1.2.2 :: x.2.1.map Prod.snd) ≤ D_V := by
      intro x hx hxGL hxG'L
      have hEq : vab5 x = vab5 x_ref := hx.trans href_v.symm
      have hL1 : x.1.1.1.vab = x_ref.1.1.1.vab := congrArg (fun z ↦ z.1.1.1) hEq
      have hL2 : x.1.1.2.vab = x_ref.1.1.2.vab := congrArg (fun z ↦ z.1.1.2) hEq
      have hG1 : x.1.2.1.vab = x_ref.1.2.1.vab := congrArg (fun z ↦ z.1.2.1) hEq
      have hG2 : x.1.2.2.vab = x_ref.1.2.2.vab := congrArg (fun z ↦ z.1.2.2) hEq
      have hC : chainVAB x.2.1 x.2.2 = chainVAB x_ref.2.1 x_ref.2.2 := congrArg Prod.snd hEq
      have hTk := chainRibbon_vab_of_chainVAB x.2.1 x_ref.2.1 x.2.2 x_ref.2.2 hC
      have hL1V : x.1.1.1.V = x_ref.1.1.1.V := congrArg Prod.fst hL1
      have hL1B : x.1.1.1.B = x_ref.1.1.1.B := congrArg (fun z ↦ z.2.2) hL1
      have hL2V : x.1.1.2.V = x_ref.1.1.2.V := congrArg Prod.fst hL2
      have hL2B : x.1.1.2.B = x_ref.1.1.2.B := congrArg (fun z ↦ z.2.2) hL2
      have hG1V : x.1.2.1.V = x_ref.1.2.1.V := congrArg Prod.fst hG1
      have hG1A : x.1.2.1.A = x_ref.1.2.1.A := congrArg (fun z ↦ z.2.1) hG1
      have hG1B : x.1.2.1.B = x_ref.1.2.1.B := congrArg (fun z ↦ z.2.2) hG1
      have hG2V : x.1.2.2.V = x_ref.1.2.2.V := congrArg Prod.fst hG2
      have hG2A : x.1.2.2.A = x_ref.1.2.2.A := congrArg (fun z ↦ z.2.1) hG2
      have hG2B : x.1.2.2.B = x_ref.1.2.2.B := congrArg (fun z ↦ z.2.2) hG2
      have hTkV : (chainRibbon x.2.1 x.2.2).V = (chainRibbon x_ref.2.1 x_ref.2.2).V :=
        congrArg Prod.fst hTk
      have hTkA : (chainRibbon x.2.1 x.2.2).A = (chainRibbon x_ref.2.1 x_ref.2.2).A :=
        congrArg (fun z ↦ z.2.1) hTk
      have hTkB : (chainRibbon x.2.1 x.2.2).B = (chainRibbon x_ref.2.1 x_ref.2.2).B :=
        congrArg (fun z ↦ z.2.2) hTk
      have hILeq : leftIntersectVerts x.1.2.1 (chainRibbon x.2.1 x.2.2) x.1.2.2 = IL := by
        simp only [IL, leftIntersectVerts_eq, hG1V, hG1B, hTkV, hG2V]
      have hIReq : rightIntersectVerts x.1.2.1 (chainRibbon x.2.1 x.2.2) x.1.2.2 = IR := by
        simp only [IR, rightIntersectVerts_eq, hG2V, hG2B, hTkV, hG1V]
      have hmid_iff : IsMiddleIntersectionRibbon x.1.2.1 (chainRibbon x.2.1 x.2.2) x.1.2.2 ↔
          IsMinVertexSep x.1.2.1.simpleGraph x.1.2.1.A (x.1.2.1.B ∪ IL) x.1.2.1.A ∧
          IsMinVertexSep x.1.2.2.simpleGraph x.1.2.2.A (x.1.2.2.B ∪ IR) x.1.2.2.A := by
        rcases href_mid with ⟨_, _, h3, h4, _, _, h7⟩
        simp only [isMiddleIntersectionRibbon_iff, hILeq, hIReq, hG1B, hG2B, hTkA, hTkB]
        exact ⟨fun h ↦ ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
          fun ⟨hm1, hm2⟩ ↦ ⟨hxGL, hxG'L, h3, h4, hm1, hm2, h7⟩⟩
      have hpc_x : IsProperlyComposableTriple x.1.1.1
          (chainRibbon ((x.1.2.1, x.1.2.2) :: x.2.1) x.2.2) x.1.1.2 := by
        simpa only [isProperlyComposableTriple_eq, leftIntersectVerts_eq, rightIntersectVerts_eq,
          chainRibbon_nil, chainRibbon_cons_V, chainRibbon_cons_E, chainRibbon_cons_A,
            chainRibbon_cons_B, hL1V, hL1B, hL2V, hL2B, hG1V, hG1A, hG2V, hG2A, hTkV] using href_pc
      have hfst_vab : (x.1.2.1 :: x.2.1.map Prod.fst).map Ribbon.vab =
          (x_ref.1.2.1 :: x_ref.2.1.map Prod.fst).map Ribbon.vab := by
        simp only [List.map_cons, List.cons.injEq, hG1, true_and]
        have h1 : (x.2.1.map fun q ↦ (q.1.vab, q.2.vab)) =
            x_ref.2.1.map fun q ↦ (q.1.vab, q.2.vab) := congrArg Prod.fst hC
        have h2 := congrArg (List.map Prod.fst) h1
        simpa [List.map_map, Function.comp_def] using h2
      have hsnd_vab : (x.1.2.2 :: x.2.1.map Prod.snd).map Ribbon.vab =
          (x_ref.1.2.2 :: x_ref.2.1.map Prod.snd).map Ribbon.vab := by
        simp only [List.map_cons, List.cons.injEq, hG2, true_and]
        have h1 : (x.2.1.map fun q ↦ (q.1.vab, q.2.vab)) =
            x_ref.2.1.map fun q ↦ (q.1.vab, q.2.vab) := congrArg Prod.fst hC
        have h2 := congrArg (List.map Prod.snd) h1
        simpa [List.map_map, Function.comp_def] using h2
      refine ⟨hILeq, hIReq, hmid_iff, hpc_x, ?_, ?_⟩
      · rw [properVertsWith_of_vab _ x.1.1.1 x_ref.1.1.1 _ hL1 hfst_vab]; exact href_pv1
      · rw [properVertsWith_of_vab _ x.1.1.2 x_ref.1.1.2 _ hL2 hsnd_vab]; exact href_pv2
    -- Biject LHS fiber onto 5-fold product of `AugRibbon` fibers, apply `five_mat_sum_mul`, and
    -- condition all 5 factors!
    let fibL := (augLeftSet n d D_V).filter fun U ↦ U.vab = v.1.1.1
    let fibL' := (augLeftSet n d D_V).filter fun U ↦ U.vab = v.1.1.2
    let fibG := (S_G IL).filter fun U ↦ U.vab = v.1.2.1
    let fibG' := (S_G' IR).filter fun U ↦ U.vab = v.1.2.2
    let fibC := chains.filter fun c ↦ chainVAB c.1 c.2 = v.2
    let fibL_sp := ((augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)).filter
      fun U ↦ U.vab = v.1.1.1
    let fibL'_sp := ((augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)).filter
      fun U ↦ U.vab = v.1.1.2
    let fibG_sp := ((augMidIntSet n d D_V capG IL).filter (AugRibbon.IsSparse 10)).filter
      fun U ↦ U.vab = v.1.2.1
    let fibG'_sp := ((augMidIntSet n d D_V capG' IR).filter (AugRibbon.IsSparse 10)).filter
      fun U ↦ U.vab = v.1.2.2
    let fibC_sp := (sparseValidMidIntChainsSk n d D_V C j).filter fun c ↦ chainVAB c.1 c.2 = v.2
    have hL_bij : ∑ x₀ ∈ rawBad.filter (fun x ↦ vab5 x = v),
          ((AugRibbon.mFactor p x₀.1.1.1 * ribbonCoeff k p x₀.1.1.1) •
              (augLeftOfMid x₀.1.1.1).subMatrix d p ω) *
            augChainMat n d k p ω ((x₀.1.2.1, x₀.1.2.2) :: x₀.2.1) x₀.2.2 *
            ((AugRibbon.mFactor p x₀.1.1.2 * ribbonCoeff k p x₀.1.1.2) •
              (augLeftOfMid x₀.1.1.2).subMatrix d p ω)ᵀ =
        ∑ y ∈ (((fibL ×ˢ fibL') ×ˢ (fibG ×ˢ fibG')) ×ˢ fibC),
          (stdWeight k p y.1.1.1 • y.1.1.1.subMatrix d p ω) *
            ((stdWeight k p y.1.2.1 • y.1.2.1.subMatrix d p ω) *
              augChainMat n d k p ω y.2.1 y.2.2 *
              (stdWeight k p y.1.2.2 • y.1.2.2.subMatrix d p ω)ᵀ) *
            (stdWeight k p y.1.1.2 • y.1.1.2.subMatrix d p ω)ᵀ := by
      refine Finset.sum_bij (fun x _ ↦
        (((augLeftOfMid x.1.1.1, augLeftOfMid x.1.1.2),
          (augLeftOfMid x.1.2.1, augLeftOfMid x.1.2.2)), x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hx
        obtain ⟨hpr, hmid, _, _, _, hPG, hPG'⟩ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hb
        obtain ⟨h4, hc⟩ := Finset.mem_product.mp hpr
        obtain ⟨hLL', hGG'⟩ := Finset.mem_product.mp h4
        obtain ⟨hL, hL'⟩ := Finset.mem_product.mp hLL'
        obtain ⟨hG, hG'⟩ := Finset.mem_product.mp hGG'
        have hvs := hvab_same x hv hmid.1 hmid.2.1
        have ⟨hm1, hm2⟩ := hvs.2.2.1.mp hmid
        simp only [Finset.mem_product, Finset.mem_filter, fibL, fibL', fibG, fibG', fibC,
          hSG_iff, hSG'_iff]
        have hv1 : (augLeftOfMid x.1.1.1).vab = v.1.1.1 := congrArg (fun z ↦ z.1.1.1) hv
        have hv2 : (augLeftOfMid x.1.1.2).vab = v.1.1.2 := congrArg (fun z ↦ z.1.1.2) hv
        have hv3 : (augLeftOfMid x.1.2.1).vab = v.1.2.1 := congrArg (fun z ↦ z.1.2.1) hv
        have hv4 : (augLeftOfMid x.1.2.2).vab = v.1.2.2 := congrArg (fun z ↦ z.1.2.2) hv
        have hv5 : chainVAB x.2.1 x.2.2 = v.2 := congrArg Prod.snd hv
        exact ⟨⟨⟨⟨Finset.mem_image_of_mem _ hL, hv1⟩, ⟨Finset.mem_image_of_mem _ hL', hv2⟩⟩,
          ⟨⟨⟨hG, hm1, hPG⟩, hv3⟩, ⟨⟨hG', hm2, hPG'⟩, hv4⟩⟩⟩, ⟨hc, hv5⟩⟩
      · intro x₁ _ x₂ _ hEq
        simp only [Prod.mk.injEq] at hEq
        exact Prod.ext (Prod.ext
          (Prod.ext (augLeftOfMid_inj hEq.1.1.1) (augLeftOfMid_inj hEq.1.1.2))
          (Prod.ext (augLeftOfMid_inj hEq.1.2.1) (augLeftOfMid_inj hEq.1.2.2))) hEq.2
      · intro ⟨⟨⟨UL, UL'⟩, ⟨UG, UG'⟩⟩, c⟩ hy
        simp only [Finset.mem_product, Finset.mem_filter, fibL, fibL', fibG, fibG', fibC] at hy
        obtain ⟨⟨⟨⟨hL, hv1⟩, ⟨hL', hv2⟩⟩, ⟨⟨hG, hv3⟩, ⟨hG', hv4⟩⟩⟩, ⟨hc, hv5⟩⟩ := hy
        obtain ⟨L, hLm, rfl⟩ := Finset.mem_image.mp hL
        obtain ⟨L', hL'm, rfl⟩ := Finset.mem_image.mp hL'
        obtain ⟨G, rfl⟩ := hSG_mem IL UG hG
        obtain ⟨G', rfl⟩ := hSG'_mem IR UG' hG'
        obtain ⟨hGm, hm1, hPG⟩ := (hSG_iff IL G).mp hG
        obtain ⟨hG'm, hm2, hPG'⟩ := (hSG'_iff IR G').mp hG'
        have hvx : vab5 (((L, L'), (G, G')), c) = v :=
          Prod.ext (Prod.ext (Prod.ext hv1 hv2) (Prod.ext hv3 hv4)) hv5
        have hGL : G.IsLeft := (Finset.mem_filter.mp (Finset.mem_filter.mp hGm).1).2
        have hG'L : G'.IsLeft := (Finset.mem_filter.mp (Finset.mem_filter.mp hG'm).1).2
        have hvs := hvab_same (((L, L'), (G, G')), c) hvx hGL hG'L
        refine ⟨(((L, L'), (G, G')), c), Finset.mem_filter.mpr
          ⟨(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hLm, hL'm⟩,
              Finset.mem_product.mpr ⟨hGm, hG'm⟩⟩, hc⟩,
            hvs.2.2.1.mpr ⟨hm1, hm2⟩, hvs.2.2.2.1, hvs.2.2.2.2.1, hvs.2.2.2.2.2, hPG, hPG'⟩, hvx⟩,
          rfl⟩
      · intro x _; simp only [augChainMat_cons, stdWeight_eq]; rfl
    have hR_bij : ∑ x₀ ∈ spTuples.filter (fun x ↦ vab5 x = v),
          (leftCondWeight n d D_V k p (augLeftOfMid x₀.1.1.1) •
              (augLeftOfMid x₀.1.1.1).subMatrix d p ω) *
            ((wG (leftIntersectVerts x₀.1.2.1 (chainRibbon x₀.2.1 x₀.2.2) x₀.1.2.2)
                (augLeftOfMid x₀.1.2.1) • (augLeftOfMid x₀.1.2.1).subMatrix d p ω) *
              sparseAugChainMat n d D_V C k p ω x₀.2.1 x₀.2.2 *
              (wG' (rightIntersectVerts x₀.1.2.1 (chainRibbon x₀.2.1 x₀.2.2) x₀.1.2.2)
                (augLeftOfMid x₀.1.2.2) • (augLeftOfMid x₀.1.2.2).subMatrix d p ω)ᵀ) *
            (leftCondWeight n d D_V k p (augLeftOfMid x₀.1.1.2) •
              (augLeftOfMid x₀.1.1.2).subMatrix d p ω)ᵀ =
        ∑ y ∈ (((fibL_sp ×ˢ fibL'_sp) ×ˢ (fibG_sp ×ˢ fibG'_sp)) ×ˢ fibC_sp),
          (leftCondWeight n d D_V k p y.1.1.1 • y.1.1.1.subMatrix d p ω) *
            ((wG IL y.1.2.1 • y.1.2.1.subMatrix d p ω) *
              sparseAugChainMat n d D_V C k p ω y.2.1 y.2.2 *
              (wG' IR y.1.2.2 • y.1.2.2.subMatrix d p ω)ᵀ) *
            (leftCondWeight n d D_V k p y.1.1.2 • y.1.1.2.subMatrix d p ω)ᵀ := by
      refine Finset.sum_bij (fun x _ ↦
        (((augLeftOfMid x.1.1.1, augLeftOfMid x.1.1.2),
          (augLeftOfMid x.1.2.1, augLeftOfMid x.1.2.2)), x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hx
        obtain ⟨hpr, hmid, _, _, _⟩ := Finset.mem_filter.mp hb
        obtain ⟨h4, hc⟩ := Finset.mem_product.mp hpr
        obtain ⟨hLL', hGG'⟩ := Finset.mem_product.mp h4
        obtain ⟨hLf, hL'f⟩ := Finset.mem_product.mp hLL'
        obtain ⟨hGf, hG'f⟩ := Finset.mem_product.mp hGG'
        obtain ⟨hL, hLsp⟩ := Finset.mem_filter.mp hLf
        obtain ⟨hL', hL'sp⟩ := Finset.mem_filter.mp hL'f
        obtain ⟨hG, hGsp, hGcap⟩ := Finset.mem_filter.mp hGf
        obtain ⟨hG', hG'sp, hG'cap⟩ := Finset.mem_filter.mp hG'f
        have hvs := hvab_same x hv hmid.1 hmid.2.1
        obtain ⟨hm1, hm2⟩ := hvs.2.2.1.mp hmid
        simp only [Finset.mem_product, Finset.mem_filter, fibL_sp, fibL'_sp, fibG_sp, fibG'_sp,
          fibC_sp]
        have hv1 : (augLeftOfMid x.1.1.1).vab = v.1.1.1 := congrArg (fun z ↦ z.1.1.1) hv
        have hv2 : (augLeftOfMid x.1.1.2).vab = v.1.1.2 := congrArg (fun z ↦ z.1.1.2) hv
        have hv3 : (augLeftOfMid x.1.2.1).vab = v.1.2.1 := congrArg (fun z ↦ z.1.2.1) hv
        have hv4 : (augLeftOfMid x.1.2.2).vab = v.1.2.2 := congrArg (fun z ↦ z.1.2.2) hv
        have hv5 : chainVAB x.2.1 x.2.2 = v.2 := congrArg Prod.snd hv
        exact ⟨⟨⟨⟨⟨Finset.mem_image_of_mem _ hL, hLsp⟩, hv1⟩,
          ⟨⟨Finset.mem_image_of_mem _ hL', hL'sp⟩, hv2⟩⟩,
          ⟨⟨⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hG, hm1, hGcap⟩), hGsp⟩, hv3⟩,
          ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hG', hm2, hG'cap⟩), hG'sp⟩, hv4⟩⟩⟩,
          ⟨hc, hv5⟩⟩
      · intro x₁ _ x₂ _ hEq
        simp only [Prod.mk.injEq] at hEq
        exact Prod.ext (Prod.ext
          (Prod.ext (augLeftOfMid_inj hEq.1.1.1) (augLeftOfMid_inj hEq.1.1.2))
          (Prod.ext (augLeftOfMid_inj hEq.1.2.1) (augLeftOfMid_inj hEq.1.2.2))) hEq.2
      · intro ⟨⟨⟨UL, UL'⟩, ⟨UG, UG'⟩⟩, c⟩ hy
        simp only [Finset.mem_product, Finset.mem_filter, fibL_sp, fibL'_sp, fibG_sp, fibG'_sp,
          fibC_sp] at hy
        obtain ⟨⟨⟨⟨⟨hL, hLsp⟩, hv1⟩, ⟨⟨hL', hL'sp⟩, hv2⟩⟩,
          ⟨⟨⟨hG, hGsp⟩, hv3⟩, ⟨⟨hG', hG'sp⟩, hv4⟩⟩⟩, ⟨hc, hv5⟩⟩ := hy
        obtain ⟨L, hLm, rfl⟩ := Finset.mem_image.mp hL
        obtain ⟨L', hL'm, rfl⟩ := Finset.mem_image.mp hL'
        obtain ⟨G, hGf, rfl⟩ := Finset.mem_image.mp hG
        obtain ⟨G', hG'f, rfl⟩ := Finset.mem_image.mp hG'
        obtain ⟨hGm, hm1, hGcap⟩ := Finset.mem_filter.mp hGf
        obtain ⟨hG'm, hm2, hG'cap⟩ := Finset.mem_filter.mp hG'f
        have hvx : vab5 (((L, L'), (G, G')), c) = v :=
          Prod.ext (Prod.ext (Prod.ext hv1 hv2) (Prod.ext hv3 hv4)) hv5
        have hGL : G.IsLeft := (Finset.mem_filter.mp (Finset.mem_filter.mp hGm).1).2
        have hG'L : G'.IsLeft := (Finset.mem_filter.mp (Finset.mem_filter.mp hG'm).1).2
        have hvs := hvab_same (((L, L'), (G, G')), c) hvx hGL hG'L
        refine ⟨(((L, L'), (G, G')), c), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hLm, hLsp⟩,
              Finset.mem_filter.mpr ⟨hL'm, hL'sp⟩⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hGm, hGsp, hGcap⟩,
              Finset.mem_filter.mpr ⟨hG'm, hG'sp, hG'cap⟩⟩⟩, hc⟩,
          hvs.2.2.1.mpr ⟨hm1, hm2⟩, hvs.2.2.2.1, hvs.2.2.2.2.1, hvs.2.2.2.2.2⟩, hvx⟩, rfl⟩
      · intro x hx
        have hmid := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
        have hvs := hvab_same x (Finset.mem_filter.mp hx).2 hmid.1 hmid.2.1
        rw [hvs.1, hvs.2.1]
    rw [hL_bij, hR_bij,
      five_mat_sum_mul fibL fibL' fibG fibG' fibC (stdWeight k p) (stdWeight k p) (stdWeight k p)
        (stdWeight k p) (fun c ↦ augChainMat n d k p ω c.1 c.2) p ω,
      five_mat_sum_mul fibL_sp fibL'_sp fibG_sp fibG'_sp fibC_sp
        (leftCondWeight n d D_V k p) (leftCondWeight n d D_V k p) (wG IL) (wG' IR)
        (fun c ↦ sparseAugChainMat n d D_V C k p ω c.1 c.2) p ω]
    have hsw : ∀ v₀ : Finset (Fin n) × Finset (Fin n) × Finset (Fin n),
        ((augLeftSet n d D_V).filter fun U ↦ U.vab = v₀).filter (AugRibbon.IsSparse 9) =
          ((augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)).filter fun U ↦ U.vab = v₀ :=
      fun v₀ ↦ by ext U; simp only [Finset.mem_filter]; tauto
    dsimp only [fibL, fibL', fibG, fibG', fibC, fibL_sp, fibL'_sp, fibG_sp, fibG'_sp, fibC_sp]
    have hch_eq : (∑ c ∈ chains.filter fun c ↦ chainVAB c.1 c.2 = v.2,
          augChainMat n d k p ω c.1 c.2) =
        ∑ c ∈ (sparseValidMidIntChainsSk n d D_V C j).filter fun c ↦ chainVAB c.1 c.2 = v.2,
          sparseAugChainMat n d D_V C k p ω c.1 c.2 :=
      (Finset.sum_congr (by ext c; simp [chains]) fun _ _ ↦ rfl).trans
        ((sum_chain_vab_eq_sparse (d := d) (C := C) (k := k) hp0 hp1 hsparse j v.2).trans
          (Finset.sum_congr (by ext c; simp) fun _ _ ↦ rfl))
    rw [left_vab_cond_eq hp0 hp1 hsparse v.1.1.1, hsw v.1.1.1,
      left_vab_cond_eq hp0 hp1 hsparse v.1.1.2, hsw v.1.1.2,
      hSG_cond IL v.1.2.1, hSG'_cond IR v.1.2.2, hch_eq]
  · push Not at hne
    rw [hne.1, hne.2, Finset.sum_empty, Finset.sum_empty]

/-- **Exact sparse conditioning identity for `augTEdgeStep`**: on any locally `7`-sparse graph `ω`,
when `1 ≤ d` and `C ≤ D_V ^ 2`, `augTEdgeStep = sparseAugTEdgeStepL + sparseAugTEdgeStepR`. -/
theorem augTEdgeStep_eq_sparse {n d D_V C j : ℕ} {k p : ℝ} (hd : 1 ≤ d) (hC_le : C ≤ D_V ^ 2)
    (hp0 : 0 < p) (hp1 : p < 1) {ω : NonDiagEdge n → Bool}
    (hsparse : IsLocallySparse D_V 7 ω) :
    augTEdgeStep n d D_V C j k p ω =
      sparseAugTEdgeStepL n d D_V C j k p ω + sparseAugTEdgeStepR n d D_V C j k p ω := by
  classical
  have hsq_cap : ∀ G ∈ validLeftMidSkeletons n d D_V, G.midEdges.card ≤ G.V.card + D_V ^ 2 * d :=
    fun G hG ↦ by
      have hV : G.V.card ≤ D_V :=
        (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).1).2.2.2
      have h1 := properRibbon_midEdges_le_sq hV
      have h2 : D_V ^ 2 ≤ D_V ^ 2 * d := Nat.le_mul_of_pos_right _ hd
      omega
  have hL_br := step_branch_eq_sparse (n := n) (d := d) (D_V := D_V) (C := C) (j := j)
    (capG := D_V ^ 2) (capG' := D_V ^ 2) (k := k) (p := p) hd hp0 hp1 hsparse
    (fun G ↦ G.V.card + C * d < G.midEdges.card) (fun _ ↦ True)
    (augMidIntExcessSet n d D_V C) (augMidIntSet n d D_V (D_V ^ 2))
    (fun I_L U ↦ midIntExcessCondWeight n d D_V C I_L k p U)
    (fun I_R U ↦ midIntStepCondWeight n d D_V (D_V ^ 2) I_R k p U) le_rfl le_rfl
    (fun I_L U hU ↦ by
      obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp (augMidIntExcessSet_subset hU); exact ⟨G, rfl⟩)
    (fun I_R U hU ↦ by obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hU; exact ⟨G, rfl⟩)
    (fun I_L G ↦ by
      simp only [augMidIntExcessSet, mem_augMidIntSet, Finset.mem_filter]
      constructor
      · rintro ⟨⟨G₁, hG₁v, ⟨hmvs, _⟩, hEq⟩, hgt⟩
        have rfl1 : G₁ = G := augLeftOfMid_inj hEq; subst rfl1
        exact ⟨hG₁v, hmvs, hgt⟩
      · rintro ⟨hG, hmvs, hgt⟩
        exact ⟨⟨G, hG, ⟨hmvs, hsq_cap G hG⟩, rfl⟩, hgt⟩)
    (fun I_R G' ↦ by
      simp only [mem_augMidIntSet]
      constructor
      · rintro ⟨G₁, hG₁v, ⟨hmvs, _⟩, hEq⟩
        have rfl1 : G₁ = G' := augLeftOfMid_inj hEq; subst rfl1
        exact ⟨hG₁v, hmvs, trivial⟩
      · rintro ⟨hG', hmvs, _⟩
        exact ⟨G', hG', ⟨hmvs, hsq_cap G' hG'⟩, rfl⟩)
    (fun I_L v ↦ midIntExcess_vab_cond_eq hp0 hp1 hsparse v)
    (fun I_R v ↦ midInt_vab_cond_eq hp0 hp1 hsparse v)
  have hR_br := step_branch_eq_sparse (n := n) (d := d) (D_V := D_V) (C := C) (j := j)
    (capG := C) (capG' := D_V ^ 2) (k := k) (p := p) hd hp0 hp1 hsparse
    (fun G ↦ G.midEdges.card ≤ G.V.card + C * d) (fun G' ↦ G'.V.card + C * d < G'.midEdges.card)
    (augMidIntSet n d D_V C) (augMidIntExcessSet n d D_V C)
    (fun I_L U ↦ midIntStepCondWeight n d D_V C I_L k p U)
    (fun I_R U ↦ midIntExcessCondWeight n d D_V C I_R k p U) hC_le le_rfl
    (fun I_L U hU ↦ by obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hU; exact ⟨G, rfl⟩)
    (fun I_R U hU ↦ by
      obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp (augMidIntExcessSet_subset hU); exact ⟨G, rfl⟩)
    (fun I_L G ↦ by
      simp only [mem_augMidIntSet]
      constructor
      · rintro ⟨G₁, hG₁v, ⟨hmvs, hle⟩, hEq⟩
        have rfl1 : G₁ = G := augLeftOfMid_inj hEq; subst rfl1
        exact ⟨hG₁v, hmvs, hle⟩
      · rintro ⟨hG, hmvs, hle⟩
        exact ⟨G, hG, ⟨hmvs, hle⟩, rfl⟩)
    (fun I_R G' ↦ by
      simp only [augMidIntExcessSet, mem_augMidIntSet, Finset.mem_filter]
      constructor
      · rintro ⟨⟨G₁, hG₁v, ⟨hmvs, _⟩, hEq⟩, hgt⟩
        have rfl1 : G₁ = G' := augLeftOfMid_inj hEq; subst rfl1
        exact ⟨hG₁v, hmvs, hgt⟩
      · rintro ⟨hG', hmvs, hgt⟩
        exact ⟨⟨G', hG', ⟨hmvs, hsq_cap G' hG'⟩, rfl⟩, hgt⟩)
    (fun I_L v ↦ midInt_vab_cond_eq hp0 hp1 hsparse v)
    (fun I_R v ↦ midIntExcess_vab_cond_eq hp0 hp1 hsparse v)
  have hRHS_L : (validStepItemsL n d D_V C j).filter (fun y ↦
      match y.2.1.1 with
      | [] => False
      | (G₀, G'₀) :: _ =>
          G₀.midEdges.card ≤ G₀.V.card + D_V ^ 2 * d ∧
          G'₀.midEdges.card ≤ G'₀.V.card + D_V ^ 2 * d) = validStepItemsL n d D_V C j := by
    refine Finset.filter_true_of_mem fun y hy ↦ ?_
    obtain ⟨_, _, _, _, hch, ⟨G₀, G'₀, rest₀, hps, _⟩, _, _, _⟩ := validStepItemsL_props hy
    obtain ⟨hval, _, _, _⟩ := mem_validChainItems.mp hch
    rw [hps] at hval ⊢
    obtain ⟨_, _, _, hEq, _, _, _, _, _, _, hE1, hE2⟩ := hval
    rcases List.cons.inj hEq with ⟨hp, _⟩
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact ⟨hE1, hE2⟩
  have hRHS_R : (validStepItemsL n d D_V C j).filter (fun y ↦
      match y.2.1.1 with
      | [] => False
      | (G₀, G'₀) :: _ =>
          G₀.midEdges.card ≤ G₀.V.card + C * d ∧
          G'₀.midEdges.card ≤ G'₀.V.card + D_V ^ 2 * d) = validStepItemsR n d D_V C j := by
    ext y
    simp only [validStepItemsR, Finset.mem_filter]
    constructor
    · rintro ⟨hy, h⟩
      refine ⟨hy, ?_⟩
      cases hps : y.2.1.1 with
      | nil => simp [hps] at h
      | cons q _ => rcases q with ⟨G₀, G'₀⟩; simp only [hps] at h; exact h.1
    · rintro ⟨hy, h⟩
      refine ⟨hy, ?_⟩
      obtain ⟨_, _, _, _, hch, ⟨G₀, G'₀, rest₀, hps, _⟩, _, _, _⟩ := validStepItemsL_props hy
      obtain ⟨hval, _, _, _⟩ := mem_validChainItems.mp hch
      rw [hps] at hval h ⊢
      obtain ⟨_, _, _, hEq, _, _, _, _, _, _, _, hE2⟩ := hval
      rcases List.cons.inj hEq with ⟨hp, _⟩
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact ⟨h, hE2⟩
  rw [hRHS_L] at hL_br
  rw [hRHS_R] at hR_br
  -- Split `augTEdgeStep`'s index set into the disjoint union `badL ∪ badR`!
  unfold sparseAugTEdgeStepL sparseAugTEdgeStepR stepWeightL stepWeightR;
    simp only [augTEdgeStep_eq]
  dsimp only at hL_br hR_br ⊢
  rw [← hL_br, ← hR_br]
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6 | h6⟩
      · exact Or.inl ⟨h1, h2, h3, h4, h5, h6, trivial⟩
      · by_cases hle : x.1.2.1.midEdges.card ≤ x.1.2.1.V.card + C * d
        · exact Or.inr ⟨h1, h2, h3, h4, h5, hle, h6⟩
        · exact Or.inl ⟨h1, h2, h3, h4, h5, by omega, trivial⟩
    · rintro (⟨h1, h2, h3, h4, h5, h6, _⟩ | ⟨h1, h2, h3, h4, h5, _, h7⟩)
      · exact ⟨h1, h2, h3, h4, h5, Or.inl h6⟩
      · exact ⟨h1, h2, h3, h4, h5, Or.inr h7⟩
  · rw [Finset.disjoint_left]
    intro x hxL hxR
    simp only [Finset.mem_filter] at hxL hxR
    omega

end Papers.arxiv_2111_09250
