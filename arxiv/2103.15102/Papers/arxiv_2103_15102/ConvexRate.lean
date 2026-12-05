module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kupper, José Miguel Zapata, "Weakly
   maxitive set functions and their possibility distributions", arXiv:2103.15102,
   https://arxiv.org/abs/2103.15102. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Papers.arxiv_2103_15102.Defs
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Convex Rate Functions

This module formalizes Section 6 of Michael Kupper and José Miguel Zapata, *Weakly maxitive set
functions and their possibility distributions* (`arXiv:2103.15102v3`), under standard Lean axioms.
Throughout, $E$ is a locally convex Hausdorff topological real vector space endowed with the
translation-invariant preorder induced by a convex cone $E_+ \subseteq E$ containing $0$, namely
$x \le y \iff y - x \in E_+$.

## Main declarations

- Convex open basis and cone operations: `convexOpenBasis`, `mem_convexOpenBasis_iff`,
  `isTopologicalBasis_convexOpenBasis`, `hasBasisUpperLower_convexOpenBasis`,
  `isOpenUpper_upperClosure_of_isOpen`, `isOpenUpper_half_add_half`,
  `isOpenUpper_smul_add_smul`.
- Lemma 6.1: `half_mul_concentration_le_iff`,
  `convex_epigraph_minimalRate`, `minimalRate_convex_ineq`, `convexOn_minimalRate_toReal`.
- Positive dual cone and convex conjugate: `dualCone`, `mem_dualCone_iff`, `evalPairing`,
  `evalPairing_apply`, `rateConjugate`, `rateConjugate_eq_iSup`,
  `rateConjugate_eq_top_of_notMem_dualCone`.
- Proposition 6.2: `minimalRate_eq_iSup_dualCone`.
- Corollary 6.3: `eq_iSup_dualCone_of_satisfiesMLDP`.

## Source correspondence

- Paper: `arXiv:2103.15102v3`, Section 6 (`main.tex`, lines 859–943).
- Section 6 setup (`main.tex:859–867`): `convexOpenBasis`, `isTopologicalBasis_convexOpenBasis`,
  `hasBasisUpperLower_convexOpenBasis`, `isOpenUpper_half_add_half`.
- Lemma 6.1 (`\label{lem:convexRate}`, `main.tex:869–904`): `half_mul_concentration_le_iff`,
  `convex_epigraph_minimalRate`, `minimalRate_convex_ineq`, `convexOn_minimalRate_toReal`.
- Dual cone and conjugate (`main.tex:905–906`): `dualCone`, `evalPairing`, `rateConjugate`,
  `rateConjugate_eq_iSup`, `rateConjugate_eq_top_of_notMem_dualCone`.
- Proposition 6.2 (`\label{prop:conI}`, `main.tex:908–932`):
  `minimalRate_eq_iSup_dualCone`.
- Corollary 6.3 (`main.tex:935–942`): `eq_iSup_dualCone_of_satisfiesMLDP`.

## Formalization Notes

None in Section 6.
-/

public section

open Filter Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2103_15102

section HelperLemmas

private lemma isUpperSet_upperClosure' {E : Type*} [Preorder E] (A : Set E) :
    IsUpperSet (upperClosure A : Set E) :=
  (upperClosure A).upper

private lemma upperClosure_mono' {E : Type*} [Preorder E] {A B : Set E} (h : A ⊆ B) :
    (upperClosure A : Set E) ⊆ (upperClosure B : Set E) :=
  fun _ hx ↦ by
    rcases mem_upperClosure.mp hx with ⟨a, ha, hay⟩
    exact mem_upperClosure.mpr ⟨a, h ha, hay⟩

private lemma ereal_sub_le_sub_left' {a b c : EReal} (h : b ≤ c) : a - c ≤ a - b := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_right (EReal.neg_le_neg_iff.mpr h) a

private lemma isIncLsc_negInfIndicator_of_isOpenUpper {E : Type*} [TopologicalSpace E] [Preorder E]
    {A : Set E} (hA : IsOpenUpper A) : IsIncLsc (negInfIndicator A) := by
  rw [isOpenUpper_iff] at hA
  rw [isIncLsc_iff]
  refine ⟨?_, lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_, negInfIndicator_ne_top A⟩
  · intro x y hxy
    by_cases hx : x ∈ A
    · simp [hx, hA.2 hxy hx]
    · simp [hx]
  · change IsOpen {x : E | y < negInfIndicator A x}
    have hset : {x : E | y < negInfIndicator A x} = if y < 0 then A else ∅ := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx]
    rw [hset]
    split_ifs
    · exact hA.1
    · exact isOpen_empty

private lemma ereal_le_of_forall_sub_pos_add_le' {c : ℝ} {a S : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((c - ε : ℝ) : EReal) + a ≤ S) :
    (c : EReal) + a ≤ S := by
  cases a with
  | bot => simp
  | top =>
    have h1 := h 1 zero_lt_one
    simp only [EReal.coe_add_top] at h1 ⊢
    exact h1
  | coe r =>
    cases S with
    | top => exact le_top
    | bot =>
      have h1 := h 1 zero_lt_one
      rw [← EReal.coe_add] at h1
      exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
    | coe s =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      by_contra hlt
      push Not at hlt
      have h2 := h ((c + r - s) / 2) (by linarith)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h2
      linarith

private lemma ereal_sub_swap_of_ne_top' {y a b : EReal} (hy : y ≠ ⊤) (h : y + a ≤ b) :
    y - b ≤ -a := by
  cases y with
  | top => exact absurd rfl hy
  | bot => simp
  | coe r =>
    cases a with
    | bot => simp
    | top =>
      rw [EReal.coe_add_top] at h
      rw [top_le_iff.mp h]
      simp
    | coe u =>
      cases b with
      | top => simp
      | bot =>
        rw [← EReal.coe_add] at h
        exact absurd h (not_le.mpr (EReal.bot_lt_coe _))
      | coe v =>
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
        rw [← EReal.coe_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith

private lemma maxitiveIntegral_zero_const {E : Type*} [TopologicalSpace E] [Preorder E]
    (J : Concentration E) :
    maxitiveIntegral J (fun _ : E ↦ (0 : EReal)) = 0 := by
  have hconst : (fun _ : E ↦ (0 : EReal)) = fun _ : E ↦ ((0 : ℝ) : EReal) := rfl
  rw [hconst, maxitiveIntegral_of_isIncLsc J (isIncLsc_const 0)]
  apply le_antisymm
  · refine iSup_le fun d ↦ ?_
    by_cases hd : d < 0
    · have hset : {z : E | (d : EReal) < ((0 : ℝ) : EReal)} = Set.univ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, EReal.coe_lt_coe_iff]
        exact hd
      rw [hset, J.apply_univ, add_zero]
      exact EReal.coe_le_coe_iff.mpr hd.le
    · have hset : {z : E | (d : EReal) < ((0 : ℝ) : EReal)} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
          EReal.coe_le_coe_iff]
        exact not_lt.mp hd
      rw [hset, J.apply_empty, EReal.add_bot]
      exact bot_le
  · have h0 : (0 : EReal) + 0 ≤
        ⨆ d : ℝ, (d : EReal) + J {z : E | (d : EReal) < ((0 : ℝ) : EReal)} := by
      refine ereal_le_of_forall_sub_pos_add_le' fun ε hε ↦ ?_
      have hset : {z : E | ((0 - ε : ℝ) : EReal) < ((0 : ℝ) : EReal)} = Set.univ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, EReal.coe_lt_coe_iff]
        linarith
      calc ((0 - ε : ℝ) : EReal) + 0
          = ((0 - ε : ℝ) : EReal) + J Set.univ := by simp
        _ = ((0 - ε : ℝ) : EReal) +
            J {z : E | ((0 - ε : ℝ) : EReal) < ((0 : ℝ) : EReal)} := by rw [hset]
        _ ≤ _ := le_iSup
            (fun d : ℝ ↦ (d : EReal) + J {z : E | (d : EReal) < ((0 : ℝ) : EReal)}) (0 - ε)
    simpa using h0

private lemma minimalRate_coe_eq_iSup' {E : Type*} [TopologicalSpace E] [Preorder E]
    (J : Concentration E) (x : E) :
    ((minimalRate J x : ℝ≥0∞) : EReal) =
      ⨆ (f : E → EReal) (_ : IsIncLsc f), f x - maxitiveIntegral J f := by
  rw [minimalRate_def, EReal.coe_toENNReal]
  have h0 : (0 : EReal) = (0 : EReal) - maxitiveIntegral J (fun _ : E ↦ (0 : EReal)) := by
    rw [maxitiveIntegral_zero_const J, sub_zero]
  rw [h0]
  exact le_iSup_of_le (fun _ : E ↦ (0 : EReal))
    (le_iSup (fun _ : IsIncLsc (fun _ : E ↦ (0 : EReal)) ↦
      (0 : EReal) - maxitiveIntegral J (fun _ : E ↦ (0 : EReal))) (isIncLsc_const 0))

private lemma le_minimalRate_of_isIncLsc' {E : Type*} [TopologicalSpace E] [Preorder E]
    (J : Concentration E) {f : E → EReal} (hf : IsIncLsc f) (x : E) :
    f x - maxitiveIntegral J f ≤ ((minimalRate J x : ℝ≥0∞) : EReal) := by
  rw [minimalRate_coe_eq_iSup']
  exact le_iSup_of_le f (le_iSup (fun _ : IsIncLsc f ↦ f x - maxitiveIntegral J f) hf)

private lemma minimalRate_monotone' {E : Type*} [TopologicalSpace E] [Preorder E]
    (J : Concentration E) : Monotone (minimalRate J) := by
  intro x y hxy
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, minimalRate_coe_eq_iSup', minimalRate_coe_eq_iSup']
  refine iSup_le fun f ↦ iSup_le fun hf ↦ le_iSup_of_le f (le_iSup_of_le hf ?_)
  exact add_le_add_left ((isIncLsc_iff.mp hf).1 hxy) _

private lemma lowerSemicontinuous_sub_const_of_isIncLsc' {E : Type*} [TopologicalSpace E]
    [Preorder E] {f : E → EReal} (hf : IsIncLsc f) (a : EReal) :
    LowerSemicontinuous (fun x ↦ f x - a) := by
  have hf' := isIncLsc_iff.mp hf
  cases a with
  | top =>
    have hconst : (fun x : E ↦ f x - (⊤ : EReal)) = fun _ ↦ ⊥ := by
      ext x
      cases hfx : f x with
      | top => exact absurd hfx (hf'.2.2 x)
      | bot => simp
      | coe _ => simp
    rw [hconst]
    exact lowerSemicontinuous_const
  | bot =>
    refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_
    change IsOpen {x : E | y < f x - (⊥ : EReal)}
    have hset : {x : E | y < f x - (⊥ : EReal)} =
        if y < ⊤ then {x : E | (⊥ : EReal) < f x} else ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq]
      cases hfx : f x with
      | top => exact absurd hfx (hf'.2.2 x)
      | bot =>
        rw [EReal.bot_sub]
        split_ifs <;> simp [hfx]
      | coe r =>
        rw [EReal.coe_sub_bot]
        split_ifs with hy
        · simp [hy, hfx, EReal.bot_lt_coe]
        · simp [hy]
    rw [hset]
    split_ifs
    · exact hf'.2.1.isOpen_preimage ⊥
    · exact isOpen_empty
  | coe c =>
    refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_
    change IsOpen {x : E | y < f x - (c : EReal)}
    cases y with
    | bot =>
      have hset : {x : E | (⊥ : EReal) < f x - (c : EReal)} = {x : E | (⊥ : EReal) < f x} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        cases hfx : f x with
        | bot => simp [EReal.bot_sub]
        | top => exact absurd hfx (hf'.2.2 x)
        | coe r =>
          rw [← EReal.coe_sub]
          exact iff_of_true (EReal.bot_lt_coe _) (EReal.bot_lt_coe _)
      rw [hset]
      exact hf'.2.1.isOpen_preimage ⊥
    | top =>
      have hset : {x : E | (⊤ : EReal) < f x - (c : EReal)} = ∅ := by ext x; simp
      rw [hset]
      exact isOpen_empty
    | coe d =>
      have hset : {x : E | (d : EReal) < f x - (c : EReal)} =
          {x : E | ((d + c : ℝ) : EReal) < f x} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        cases hfx : f x with
        | bot => simp [EReal.bot_sub]
        | top => exact absurd hfx (hf'.2.2 x)
        | coe r =>
          rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, lt_sub_iff_add_lt]
      rw [hset]
      exact hf'.2.1.isOpen_preimage ((d + c : ℝ) : EReal)

private lemma minimalRate_lowerSemicontinuous_ereal {E : Type*} [TopologicalSpace E] [Preorder E]
    (J : Concentration E) :
    LowerSemicontinuous (fun x : E ↦ ((minimalRate J x : ℝ≥0∞) : EReal)) := by
  have heq : (fun x : E ↦ ((minimalRate J x : ℝ≥0∞) : EReal)) =
      fun x ↦ ⨆ (p : {f : E → EReal // IsIncLsc f}), p.1 x - maxitiveIntegral J p.1 := by
    ext x
    rw [minimalRate_coe_eq_iSup', iSup_subtype']
  rw [heq]
  exact lowerSemicontinuous_iSup fun p ↦
    lowerSemicontinuous_sub_const_of_isIncLsc' p.2 (maxitiveIntegral J p.1)

private lemma concentration_eq_maxitiveIntegral_negInfIndicator' {E : Type*} [TopologicalSpace E]
    [Preorder E] (J : Concentration E) {A : Set E} (hA : IsOpenUpper A) :
    J A = maxitiveIntegral J (negInfIndicator A) := by
  have hL : IsIncLsc (negInfIndicator A) := isIncLsc_negInfIndicator_of_isOpenUpper hA
  rw [maxitiveIntegral_of_isIncLsc J hL]
  apply le_antisymm
  · have h0 : (0 : ℝ) + J A ≤
        ⨆ c : ℝ, (c : EReal) + J {x : E | (c : EReal) < negInfIndicator A x} := by
      refine ereal_le_of_forall_sub_pos_add_le' fun ε hε ↦ ?_
      have hc : ((-ε : ℝ) : EReal) < 0 := EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hε)
      have hset : {x : E | ((-ε : ℝ) : EReal) < negInfIndicator A x} = A := by
        ext x
        by_cases hx : x ∈ A
        · simp [hx, hε]
        · simp [hx]
      calc (((0 - ε : ℝ) : EReal) + J A)
          = ((-ε : ℝ) : EReal) + J {x : E | ((-ε : ℝ) : EReal) < negInfIndicator A x} := by
            rw [zero_sub, hset]
        _ ≤ _ := le_iSup
            (fun c : ℝ ↦ (c : EReal) + J {x : E | (c : EReal) < negInfIndicator A x}) (-ε)
    simpa using h0
  · refine iSup_le fun c ↦ ?_
    by_cases hc : (c : EReal) < 0
    · have hset : {x : E | (c : EReal) < negInfIndicator A x} = A := by
        ext x
        by_cases hx : x ∈ A
        · simp [hx, hc]
        · simp [hx]
      rw [hset]
      calc (c : EReal) + J A ≤ (0 : EReal) + J A := add_le_add_left (le_of_lt hc) _
        _ = J A := zero_add _
    · have hset : {x : E | (c : EReal) < negInfIndicator A x} = ∅ := by
        ext x
        by_cases hx : x ∈ A
        · simp [hx, hc]
        · simp [hx]
      rw [hset, J.apply_empty, EReal.add_bot]
      exact bot_le

private lemma IsIncLsc.isOpenUpper_gt' {E : Type*} [TopologicalSpace E] [Preorder E]
    {f : E → EReal} (hf : IsIncLsc f) (c : ℝ) :
    IsOpenUpper {x : E | (c : EReal) < f x} := by
  rw [isIncLsc_iff] at hf
  rw [isOpenUpper_iff]
  exact ⟨hf.2.1.isOpen_preimage (c : EReal), fun _ _ hxy hx ↦ lt_of_lt_of_le hx (hf.1 hxy)⟩

private lemma maxitiveIntegral_mono_isIncLsc {E : Type*} [TopologicalSpace E] [Preorder E]
    (J : Concentration E) {f g : E → EReal} (hf : IsIncLsc f) (hg : IsIncLsc g) (hfg : f ≤ g) :
    maxitiveIntegral J f ≤ maxitiveIntegral J g := by
  rw [maxitiveIntegral_of_isIncLsc J hf, maxitiveIntegral_of_isIncLsc J hg]
  refine iSup_le fun c ↦ le_iSup_of_le c ?_
  have hsub : {x : E | (c : EReal) < f x} ⊆ {x : E | (c : EReal) < g x} :=
    fun x hx ↦ lt_of_lt_of_le hx (hfg x)
  exact add_le_add_right
    (J.mono (hf.isOpenUpper_gt' c).isOpenOrClosedUpper (hg.isOpenUpper_gt' c).isOpenOrClosedUpper
      hsub) _

private lemma ereal_coe_lt_add_coe_iff' (d c : ℝ) (z : EReal) :
    (d : EReal) < z + (c : EReal) ↔ ((d - c : ℝ) : EReal) < z := by
  cases z with
  | bot => simp
  | top =>
    rw [EReal.top_add_coe]
    simp only [EReal.coe_lt_top]
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    exact ⟨fun h ↦ sub_lt_iff_lt_add.mpr h, fun h ↦ sub_lt_iff_lt_add.mp h⟩

private lemma isIncLsc_add_const' {E : Type*} [TopologicalSpace E] [Preorder E]
    {f : E → EReal} (hf : IsIncLsc f) (c : ℝ) :
    IsIncLsc (fun x ↦ f x + (c : EReal)) := by
  rw [isIncLsc_iff] at hf ⊢
  refine ⟨fun _ _ hxy ↦ add_le_add_left (hf.1 hxy) _,
    lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_,
    fun x ↦ EReal.add_ne_top (hf.2.2 x) (EReal.coe_ne_top c)⟩
  change IsOpen {x : E | y < f x + (c : EReal)}
  cases y with
  | bot =>
    have hset : {x : E | (⊥ : EReal) < f x + (c : EReal)} = {x : E | (⊥ : EReal) < f x} := by
      ext x; cases f x <;> simp
    rw [hset]
    exact hf.2.1.isOpen_preimage ⊥
  | top =>
    have hset : {x : E | (⊤ : EReal) < f x + (c : EReal)} = ∅ := by ext x; simp
    rw [hset]
    exact isOpen_empty
  | coe d =>
    have hset : {x : E | (d : EReal) < f x + (c : EReal)} =
        {x : E | ((d - c : ℝ) : EReal) < f x} := by
      ext x; exact ereal_coe_lt_add_coe_iff' d c (f x)
    rw [hset]
    exact hf.2.1.isOpen_preimage ((d - c : ℝ) : EReal)

private lemma ereal_coe_add_iSup' (c : ℝ) {ι : Type*} (g : ι → EReal) :
    (⨆ i, g i) + (c : EReal) = ⨆ i, (g i + (c : EReal)) := by
  apply le_antisymm
  · set S := ⨆ i, (g i + (c : EReal))
    have hle : ∀ i, g i ≤ S + ((-c : ℝ) : EReal) := fun i ↦ by
      have hi : g i + (c : EReal) ≤ S := le_iSup (fun j ↦ g j + (c : EReal)) i
      calc g i = g i + (c : EReal) + ((-c : ℝ) : EReal) := by
            cases g i with
            | bot => simp
            | top => rw [EReal.top_add_coe, EReal.top_add_coe]
            | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
        _ ≤ S + ((-c : ℝ) : EReal) := add_le_add_left hi _
    calc (⨆ i, g i) + (c : EReal)
        ≤ (S + ((-c : ℝ) : EReal)) + (c : EReal) := add_le_add_left (iSup_le hle) _
      _ = S := by
        cases S with
        | bot => simp
        | top => rw [EReal.top_add_coe, EReal.top_add_coe]
        | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  · exact iSup_le fun i ↦ add_le_add_left (le_iSup g i) _

private lemma maxitiveIntegral_add_const_isIncLsc {E : Type*} [TopologicalSpace E] [Preorder E]
    (J : Concentration E) {f : E → EReal} (hf : IsIncLsc f) (c : ℝ) :
    maxitiveIntegral J (fun x ↦ f x + (c : EReal)) = maxitiveIntegral J f + (c : EReal) := by
  rw [maxitiveIntegral_of_isIncLsc J (isIncLsc_add_const' hf c),
    maxitiveIntegral_of_isIncLsc J hf, ereal_coe_add_iSup']
  apply le_antisymm
  · refine iSup_le fun d ↦ le_iSup_of_le (d - c) ?_
    have hset : {x : E | (d : EReal) < f x + (c : EReal)} =
        {x : E | ((d - c : ℝ) : EReal) < f x} := by
      ext x; exact ereal_coe_lt_add_coe_iff' d c (f x)
    rw [hset]
    cases J {x : E | ((d - c : ℝ) : EReal) < f x} with
    | bot => simp
    | top => rw [EReal.coe_add_top, EReal.coe_add_top, EReal.top_add_coe]
    | coe r =>
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · refine iSup_le fun d ↦ le_iSup_of_le (d + c) ?_
    have hset : {x : E | ((d + c : ℝ) : EReal) < f x + (c : EReal)} =
        {x : E | (d : EReal) < f x} := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ereal_coe_lt_add_coe_iff']
      simp [add_sub_cancel_right]
    rw [hset]
    cases J {x : E | (d : EReal) < f x} with
    | bot => simp
    | top => rw [EReal.coe_add_top, EReal.coe_add_top, EReal.top_add_coe]
    | coe r =>
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

private lemma neg_minimalRate_eq_iInf_nhds' {E : Type*} [TopologicalSpace E] [Preorder E]
    (J : Concentration E) {U : Set (Set E)} (hU : HasBasisUpperLower U) (x : E) :
    -((minimalRate J x : ℝ≥0∞) : EReal) = ⨅ (V ∈ U) (_ : x ∈ V), J (upperClosure V : Set E) := by
  apply le_antisymm
  · refine le_iInf fun V ↦ le_iInf fun hV ↦ le_iInf fun hxV ↦ ?_
    have hupV : IsOpenUpper (upperClosure V : Set E) := by
      rw [isOpenUpper_iff]
      refine ⟨isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_, isUpperSet_upperClosure' V⟩
      rcases mem_upperClosure.mp hy with ⟨z, hzV, hzy⟩
      rcases hU.isBasis.mem_nhds_iff.mp ((hU.isBasis.isOpen hV).mem_nhds hzV) with
        ⟨Uz, hUz, hzUz, hUzV⟩
      rcases hU.upper_compat hzy hUz hzUz with ⟨Uy, hUy, hyUy, hUyUz⟩
      exact Filter.mem_of_superset ((hU.isBasis.isOpen hUy).mem_nhds hyUy)
        (hUyUz.trans (upperClosure_mono' hUzV))
    have hle := le_minimalRate_of_isIncLsc' J (isIncLsc_negInfIndicator_of_isOpenUpper hupV) x
    rw [negInfIndicator_of_mem (subset_upperClosure hxV),
      ← concentration_eq_maxitiveIntegral_negInfIndicator' J hupV, zero_sub] at hle
    exact EReal.neg_le.mp hle
  · set S := ⨅ (V ∈ U) (_ : x ∈ V), J (upperClosure V : Set E)
    suffices h : ((minimalRate J x : ℝ≥0∞) : EReal) ≤ -S from EReal.le_neg_of_le_neg h
    rw [minimalRate_coe_eq_iSup']
    refine iSup_le fun f ↦ iSup_le fun hf ↦ ?_
    have hf' := isIncLsc_iff.mp hf
    cases hfx : f x with
    | top => exact absurd hfx (hf'.2.2 x)
    | bot => simp
    | coe y =>
      have hS : (y : EReal) + S ≤ maxitiveIntegral J f := by
        refine ereal_le_of_forall_sub_pos_add_le' fun ε hε ↦ ?_
        have hopen : IsOpen {z : E | ((y - ε : ℝ) : EReal) < f z} :=
          hf'.2.1.isOpen_preimage ((y - ε : ℝ) : EReal)
        have hxmem : x ∈ {z : E | ((y - ε : ℝ) : EReal) < f z} := by
          simp only [Set.mem_ofPred_eq, hfx, EReal.coe_lt_coe_iff]
          linarith
        rcases hU.isBasis.mem_nhds_iff.mp (hopen.mem_nhds hxmem) with ⟨V, hV, hxV, hVW⟩
        have hupV : IsOpenUpper (upperClosure V : Set E) := by
          rw [isOpenUpper_iff]
          refine ⟨isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_, isUpperSet_upperClosure' V⟩
          rcases mem_upperClosure.mp hz with ⟨v, hvV, hvz⟩
          rcases hU.isBasis.mem_nhds_iff.mp ((hU.isBasis.isOpen hV).mem_nhds hvV) with
            ⟨Uv, hUv, hvUv, hUvV⟩
          rcases hU.upper_compat hvz hUv hvUv with ⟨Uz, hUz, hzUz, hUzUv⟩
          exact Filter.mem_of_superset ((hU.isBasis.isOpen hUz).mem_nhds hzUz)
            (hUzUv.trans (upperClosure_mono' hUvV))
        set g : E → EReal := fun z ↦
          negInfIndicator (upperClosure V : Set E) z + ((y - ε : ℝ) : EReal)
        have hg : IsIncLsc g :=
          isIncLsc_add_const' (isIncLsc_negInfIndicator_of_isOpenUpper hupV) (y - ε)
        have hgf : g ≤ f := fun z ↦ by
          by_cases hz : z ∈ (upperClosure V : Set E)
          · rcases mem_upperClosure.mp hz with ⟨v, hvV, hvz⟩
            simp only [g, negInfIndicator_of_mem hz, zero_add]
            exact le_of_lt (lt_of_lt_of_le (hVW hvV) (hf'.1 hvz))
          · simp [g, negInfIndicator_of_notMem hz]
        have hJ : J (upperClosure V : Set E) + ((y - ε : ℝ) : EReal) ≤ maxitiveIntegral J f := by
          rw [concentration_eq_maxitiveIntegral_negInfIndicator' J hupV,
            ← maxitiveIntegral_add_const_isIncLsc J
              (isIncLsc_negInfIndicator_of_isOpenUpper hupV) (y - ε)]
          exact maxitiveIntegral_mono_isIncLsc J hg hf hgf
        calc ((y - ε : ℝ) : EReal) + S
            = S + ((y - ε : ℝ) : EReal) := add_comm _ _
          _ ≤ J (upperClosure V : Set E) + ((y - ε : ℝ) : EReal) :=
              add_le_add_left (iInf_le_of_le V (iInf_le_of_le hV (iInf_le _ hxV))) _
          _ ≤ maxitiveIntegral J f := hJ
      exact ereal_sub_swap_of_ne_top' (EReal.coe_ne_top y) hS

end HelperLemmas

section ConvexOpenBasis

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The family of all convex open subsets of a real topological vector space $E$. -/
def convexOpenBasis : Set (Set E) :=
  {U : Set E | IsOpen U ∧ Convex ℝ U}

@[simp]
lemma mem_convexOpenBasis_iff {U : Set E} :
    U ∈ convexOpenBasis E ↔ IsOpen U ∧ Convex ℝ U :=
  Iff.rfl

/-- In a locally convex topological real vector space (with continuous addition and scalar
multiplication), the family `convexOpenBasis E` is a basis for the topology of $E$
(`main.tex:866`, `1279`). -/
theorem isTopologicalBasis_convexOpenBasis [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] :
    TopologicalSpace.IsTopologicalBasis (convexOpenBasis E) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.1) fun x U hxU hU ↦ ?_
  have hmem : U - {x} ∈ (𝓝 (0 : E)) := by
    have hopen : IsOpen ((fun z : E ↦ z + x) ⁻¹' U) :=
      hU.preimage (continuous_id.add continuous_const)
    have h0 : (0 : E) ∈ (fun z : E ↦ z + x) ⁻¹' U := by simpa using hxU
    refine Filter.mem_of_superset (hopen.mem_nhds h0) fun z hz ↦ ?_
    exact ⟨z + x, hz, x, rfl, by simp⟩
  rcases (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp hmem with
    ⟨V, ⟨h0V, hV_open, hV_conv⟩, hVU⟩
  refine ⟨(fun z ↦ z - x) ⁻¹' V, ⟨hV_open.preimage (continuous_id.sub continuous_const),
    hV_conv.affine_preimage (AffineMap.id ℝ E - AffineMap.const ℝ E x)⟩, ?_, ?_⟩
  · simpa using h0V
  · intro z hz
    rcases hVU hz with ⟨u, huU, w, hwx, hzu⟩
    rw [mem_singleton_iff] at hwx
    subst hwx
    have heq : z = u := sub_left_injective hzu.symm
    rwa [heq]

/-- For a locally convex topological real vector space $E$ endowed with a translation-invariant
preorder `x ≤ y ↔ y - x ∈ E_plus` induced by a cone `E_plus`, `convexOpenBasis E` satisfies
Assumption 3.1 (`HasBasisUpperLower`) (`main.tex:865–866`). -/
theorem hasBasisUpperLower_convexOpenBasis [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [Preorder E] {E_plus : Set E}
    (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ E_plus) :
    HasBasisUpperLower (convexOpenBasis E) := by
  refine ⟨isTopologicalBasis_convexOpenBasis E, ?_, ?_⟩
  · intro x y hxy Ux hUx hxUx
    set d : E := y - x
    have hd : d ∈ E_plus := (hle x y).mp hxy
    have hUx' := (mem_convexOpenBasis_iff E).mp hUx
    have hpre_open : IsOpen ((fun z : E ↦ z - d) ⁻¹' Ux) :=
      hUx'.1.preimage (continuous_id.sub continuous_const)
    have hpre_conv : Convex ℝ ((fun z : E ↦ z - d) ⁻¹' Ux) :=
      hUx'.2.affine_preimage (AffineMap.id ℝ E - AffineMap.const ℝ E d)
    refine ⟨(fun z : E ↦ z - d) ⁻¹' Ux, ⟨hpre_open, hpre_conv⟩, ?_, fun z hz ↦ ?_⟩
    · simpa [d, sub_sub_cancel] using hxUx
    · refine mem_upperClosure.mpr ⟨z - d, hz, ?_⟩
      rw [hle]
      simpa [d, sub_sub_self] using hd
  · intro x y hxy Uy hUy hyUy
    set d : E := y - x
    have hd : d ∈ E_plus := (hle x y).mp hxy
    have hUy' := (mem_convexOpenBasis_iff E).mp hUy
    have hpre_open : IsOpen ((fun z : E ↦ z + d) ⁻¹' Uy) :=
      hUy'.1.preimage (continuous_id.add continuous_const)
    have hpre_conv : Convex ℝ ((fun z : E ↦ z + d) ⁻¹' Uy) :=
      hUy'.2.affine_preimage (AffineMap.id ℝ E + AffineMap.const ℝ E d)
    refine ⟨(fun z : E ↦ z + d) ⁻¹' Uy, ⟨hpre_open, hpre_conv⟩, ?_, fun z hz ↦ ?_⟩
    · simpa [d, add_sub_cancel] using hyUy
    · refine mem_lowerClosure.mpr ⟨z + d, hz, ?_⟩
      rw [hle]
      simpa [d, add_sub_cancel_left] using hd

end ConvexOpenBasis

section ConeOperations

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E]

/-- In a topological abelian group $E$ with preorder induced by a cone/submonoid $E_+$, if
$U \subseteq E$ is open, then ${\uparrow}U \in \mathcal{O}^\uparrow$. -/
theorem isOpenUpper_upperClosure_of_isOpen [IsTopologicalAddGroup E] [Preorder E]
    {E_plus : Set E} (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ E_plus)
    {U : Set E} (hU : IsOpen U) :
    IsOpenUpper (upperClosure U : Set E) := by
  rw [isOpenUpper_iff]
  refine ⟨?_, isUpperSet_upperClosure' U⟩
  have heq : (upperClosure U : Set E) = U + E_plus := by
    ext y
    simp only [SetLike.mem_coe, mem_upperClosure, hle, Set.mem_add]
    refine ⟨fun ⟨u, hu, hyu⟩ ↦ ⟨u, hu, y - u, hyu, add_sub_cancel u y⟩, ?_⟩
    rintro ⟨u, hu, p, hp, rfl⟩
    exact ⟨u, hu, by simpa [add_sub_cancel_left] using hp⟩
  rw [heq]
  exact hU.add_right

variable [Module ℝ E]

/-- If $A, B \in \mathcal{O}^\uparrow$ in a topological vector space with preorder induced by a
convex cone $E_+$, then $\frac{1}{2}A + \frac{1}{2}B \in \mathcal{O}^\uparrow$ (`main.tex:872`,
`887`). -/
theorem isOpenUpper_half_add_half [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Preorder E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {A B : Set E} (hA : IsOpenUpper A) (hB : IsOpenUpper B) :
    IsOpenUpper (((1 / 2 : ℝ) • A) + ((1 / 2 : ℝ) • B)) := by
  rw [isOpenUpper_iff] at hA hB ⊢
  refine ⟨(hA.1.smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)).add_right, fun x y hxy hx ↦ ?_⟩
  rcases Set.mem_add.mp hx with ⟨a', ha', b', hb', rfl⟩
  rcases Set.mem_smul_set.mp ha' with ⟨a, ha, rfl⟩
  rcases Set.mem_smul_set.mp hb' with ⟨b, hb, rfl⟩
  have hd : y - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) ∈ (E_plus : Set E) := (hle _ _).mp hxy
  have h2d : (2 : ℝ) • (y - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)) ∈ (E_plus : Set E) :=
    E_plus.smul_mem (by norm_num : (0 : ℝ) < 2) hd
  set d := y - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)
  have hle_b : b ≤ b + (2 : ℝ) • d := by
    rw [hle]
    simpa [add_sub_cancel_left] using h2d
  have hb2 : b + (2 : ℝ) • d ∈ B := hB.2 hle_b hb
  have hy_eq : y = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (b + (2 : ℝ) • d) := by
    rw [smul_add, smul_smul]
    norm_num
    simp only [d]
    abel
  rw [hy_eq]
  exact Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb2)

/-- More generally, for any $a, b > 0$ and open upper sets $A, B \in \mathcal{O}^\uparrow$,
$a \cdot A + b \cdot B \in \mathcal{O}^\uparrow$. -/
theorem isOpenUpper_smul_add_smul [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Preorder E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {A B : Set E} (hA : IsOpenUpper A)
    (hB : IsOpenUpper B) :
    IsOpenUpper ((a • A) + (b • B)) := by
  rw [isOpenUpper_iff] at hA hB ⊢
  refine ⟨(hA.1.smul₀ ha.ne').add_right, fun x y hxy hx ↦ ?_⟩
  rcases Set.mem_add.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rcases Set.mem_smul_set.mp hx₁ with ⟨u, huA, rfl⟩
  rcases Set.mem_smul_set.mp hx₂ with ⟨v, hvB, rfl⟩
  have hd : y - (a • u + b • v) ∈ (E_plus : Set E) := (hle _ _).mp hxy
  have hbd : b⁻¹ • (y - (a • u + b • v)) ∈ (E_plus : Set E) :=
    E_plus.smul_mem (inv_pos.mpr hb) hd
  have hv' : v + b⁻¹ • (y - (a • u + b • v)) ∈ B := by
    refine hB.2 ((hle _ _).mpr ?_) hvB
    simpa [add_sub_cancel_left] using hbd
  have hy_eq : y = a • u + b • (v + b⁻¹ • (y - (a • u + b • v))) := by
    rw [smul_add, smul_inv_smul₀ hb.ne']
    abel
  rw [hy_eq]
  exact Set.add_mem_add (Set.smul_mem_smul_set huA) (Set.smul_mem_smul_set hv')

end ConeOperations

section Lemma6_1

private lemma ereal_half_mul_add_half_mul_eq {a b : EReal} :
    ((1 / 2 : ℝ) : EReal) * a + ((1 / 2 : ℝ) : EReal) * b = ((1 / 2 : ℝ) : EReal) * (a + b) := by
  rw [← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (by norm_num))
    (EReal.coe_ne_top _)]

private lemma ereal_half_mul_le_iff {a b c : EReal} :
    ((1 / 2 : ℝ) : EReal) * a + ((1 / 2 : ℝ) : EReal) * b ≤ c ↔
      a + b ≤ (2 : EReal) * c := by
  rw [ereal_half_mul_add_half_mul_eq]
  constructor
  · intro h
    have h2 := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2))
    have h1 : ((2 : ℝ) : EReal) * (((1 / 2 : ℝ) : EReal) * (a + b)) = a + b := by
      rw [← mul_assoc, ← EReal.coe_mul]
      norm_num
    change ((2 : ℝ) : EReal) * (((1 / 2 : ℝ) : EReal) * (a + b)) ≤ (2 : EReal) * c at h2
    rw [h1] at h2
    exact h2
  · intro h
    have hhalf := mul_le_mul_of_nonneg_left h
      (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have h1 : ((1 / 2 : ℝ) : EReal) * (((2 : ℝ) : EReal) * c) = c := by
      rw [← mul_assoc, ← EReal.coe_mul]
      norm_num
    change ((1 / 2 : ℝ) : EReal) * (a + b) ≤ ((1 / 2 : ℝ) : EReal) * (((2 : ℝ) : EReal) * c)
      at hhalf
    rw [h1] at hhalf
    exact hhalf

/-- Equivalence between the midpoint concentration condition of Lemma 6.1 and its doubled form
$J_{{\uparrow}U} + J_{{\uparrow}V} \le 2 J_{\frac{1}{2}{\uparrow}U + \frac{1}{2}{\uparrow}V}$. -/
theorem half_mul_concentration_le_iff {E : Type*} [TopologicalSpace E] [Preorder E]
    (J : Concentration E) (A B C : Set E) :
    ((1 / 2 : ℝ) : EReal) * J A + ((1 / 2 : ℝ) : EReal) * J B ≤ J C ↔
      J A + J B ≤ (2 : EReal) * J C :=
  ereal_half_mul_le_iff

private lemma ereal_sub_inf_inv_le_of_forall {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → (a - (ε : EReal)) ⊓ ((ε⁻¹ : ℝ) : EReal) ≤ b) :
    a ≤ b := by
  cases a with
  | bot => exact bot_le
  | top =>
    cases hb : b with
    | top => exact le_rfl
    | bot =>
      have h1 := h 1 zero_lt_one
      rw [hb, EReal.top_sub_coe, top_inf_eq] at h1
      exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
    | coe s =>
      set ε := (max (|s| + 1) 1)⁻¹
      have hε : 0 < ε := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      have h1 := h ε hε
      rw [hb, EReal.top_sub_coe, top_inf_eq, EReal.coe_le_coe_iff] at h1
      have hinv : ε⁻¹ = max (|s| + 1) 1 := inv_inv _
      have hs : s ≤ |s| := le_abs_self s
      have hm : |s| + 1 ≤ max (|s| + 1) 1 := le_max_left _ _
      linarith
  | coe x =>
    have h0 : (x : EReal) + 0 ≤ b := by
      refine ereal_le_of_forall_sub_pos_add_le' fun ε hε ↦ ?_
      set δ := min ε ((|x| + 1)⁻¹)
      have hδ : 0 < δ := lt_min hε (inv_pos.mpr (by positivity))
      have hδ1 : x - δ ≤ δ⁻¹ := by
        have h1 : |x| + 1 ≤ (|x| + 1)⁻¹⁻¹ := by rw [inv_inv]
        have h2 : (|x| + 1)⁻¹⁻¹ ≤ δ⁻¹ :=
          inv_anti₀ hδ (min_le_right ε ((|x| + 1)⁻¹))
        have h3 : x ≤ |x| := le_abs_self x
        linarith
      have hle : (((x : EReal) - (δ : EReal)) ⊓ ((δ⁻¹ : ℝ) : EReal)) =
          ((x - δ : ℝ) : EReal) := by
        rw [← EReal.coe_sub, inf_eq_left]
        exact EReal.coe_le_coe_iff.mpr hδ1
      have h2 := h δ hδ
      rw [hle] at h2
      calc ((x - ε : ℝ) : EReal) + 0
          ≤ ((x - δ : ℝ) : EReal) := by
            rw [add_zero, EReal.coe_le_coe_iff]
            linarith [min_le_left ε ((|x| + 1)⁻¹)]
        _ ≤ b := h2
    simpa using h0

private lemma minimalRate_midpoint_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Preorder E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    (J : Concentration E) {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hmid : ∀ ⦃A B : Set E⦄, A ∈ U → B ∈ U →
      ((1 / 2 : ℝ) : EReal) * J (upperClosure A : Set E) +
        ((1 / 2 : ℝ) : EReal) * J (upperClosure B : Set E) ≤
      J (((1 / 2 : ℝ) • (upperClosure A : Set E)) +
        ((1 / 2 : ℝ) • (upperClosure B : Set E))))
    (x y : E) :
    ((minimalRate J ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) : ℝ≥0∞) : EReal) ≤
      ((1 / 2 : ℝ) : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
        ((1 / 2 : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal) := by
  set z : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  refine ereal_sub_inf_inv_le_of_forall fun ε hε ↦ ?_
  have hne : ((((minimalRate J z : ℝ≥0∞) : EReal) - (ε : EReal)) ⊓ ((ε⁻¹ : ℝ) : EReal)) <
      ((minimalRate J z : ℝ≥0∞) : EReal) := by
    cases hz : minimalRate J z with
    | top =>
      rw [EReal.coe_ennreal_top]
      exact lt_of_le_of_lt inf_le_right (EReal.coe_lt_top _)
    | coe r =>
      rw [EReal.coe_nnreal_eq_coe_real]
      refine lt_of_le_of_lt inf_le_left ?_
      rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]
      linarith
  rw [← EReal.neg_lt_neg_iff, neg_minimalRate_eq_iInf_nhds' J hU z] at hne
  rcases iInf_lt_iff.mp hne with ⟨W, hW⟩
  rcases iInf_lt_iff.mp hW with ⟨hWU, hW'⟩
  rcases iInf_lt_iff.mp hW' with ⟨hzW, hJW⟩
  have hO_open : IsOpen {p : E × E | (1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.2 ∈ W} :=
    (hU.isBasis.isOpen hWU).preimage
      (((continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)))
  have hxyO : (x, y) ∈ {p : E × E | (1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.2 ∈ W} := hzW
  rcases isOpen_prod_iff.mp hO_open x y hxyO with ⟨Ox, Oy, hOx, hOy, hxOx, hyOy, hOxy⟩
  rcases hU.isBasis.mem_nhds_iff.mp (hOx.mem_nhds hxOx) with ⟨A, hAU, hxA, hAOx⟩
  rcases hU.isBasis.mem_nhds_iff.mp (hOy.mem_nhds hyOy) with ⟨B, hBU, hyB, hBOy⟩
  have hupA : IsOpenUpper (upperClosure A : Set E) :=
    isOpenUpper_upperClosure_of_isOpen hle (hU.isBasis.isOpen hAU)
  have hupB : IsOpenUpper (upperClosure B : Set E) :=
    isOpenUpper_upperClosure_of_isOpen hle (hU.isBasis.isOpen hBU)
  have hupW : IsOpenUpper (upperClosure W : Set E) :=
    isOpenUpper_upperClosure_of_isOpen hle (hU.isBasis.isOpen hWU)
  have hupAB : IsOpenUpper (((1 / 2 : ℝ) • (upperClosure A : Set E)) +
      ((1 / 2 : ℝ) • (upperClosure B : Set E))) :=
    isOpenUpper_half_add_half E_plus hle hupA hupB
  have hsub_W : (((1 / 2 : ℝ) • (upperClosure A : Set E)) +
      ((1 / 2 : ℝ) • (upperClosure B : Set E))) ⊆ (upperClosure W : Set E) := by
    rintro _ ⟨a', ha', b', hb', rfl⟩
    rcases Set.mem_smul_set.mp ha' with ⟨a₀, ha₀, rfl⟩
    rcases Set.mem_smul_set.mp hb' with ⟨b₀, hb₀, rfl⟩
    rcases mem_upperClosure.mp ha₀ with ⟨a, haA, haa₀⟩
    rcases mem_upperClosure.mp hb₀ with ⟨b, hbB, hbb₀⟩
    have hw_mem : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ W :=
      hOxy (Set.mk_mem_prod (hAOx haA) (hBOy hbB))
    refine mem_upperClosure.mpr ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b, hw_mem, ?_⟩
    rw [hle]
    have hdiff : ((1 / 2 : ℝ) • a₀ + (1 / 2 : ℝ) • b₀) -
        ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) =
        (1 / 2 : ℝ) • (a₀ - a) + (1 / 2 : ℝ) • (b₀ - b) := by
      rw [smul_sub, smul_sub]
      abel
    rw [hdiff]
    exact E_plus.add_mem (E_plus.smul_mem (by norm_num) ((hle _ _).mp haa₀))
      (E_plus.smul_mem (by norm_num) ((hle _ _).mp hbb₀))
  have hJ_chain : ((1 / 2 : ℝ) : EReal) * J (upperClosure A : Set E) +
      ((1 / 2 : ℝ) : EReal) * J (upperClosure B : Set E) ≤ J (upperClosure W : Set E) :=
    (hmid hAU hBU).trans (J.mono hupAB.isOpenOrClosedUpper hupW.isOpenOrClosedUpper hsub_W)
  have hnegA : -((minimalRate J x : ℝ≥0∞) : EReal) ≤ J (upperClosure A : Set E) := by
    rw [neg_minimalRate_eq_iInf_nhds' J hU x]
    exact iInf_le_of_le A (iInf_le_of_le hAU (iInf_le _ hxA))
  have hnegB : -((minimalRate J y : ℝ≥0∞) : EReal) ≤ J (upperClosure B : Set E) := by
    rw [neg_minimalRate_eq_iInf_nhds' J hU y]
    exact iInf_le_of_le B (iInf_le_of_le hBU (iInf_le _ hyB))
  have hhalf_nonneg : (0 : EReal) ≤ ((1 / 2 : ℝ) : EReal) := EReal.coe_nonneg.mpr (by norm_num)
  have h1 : (((1 / 2 : ℝ) : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal)) ≠ ⊥ := by
    have hnn : 0 ≤ ((1 / 2 : ℝ) : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) :=
      EReal.mul_nonneg hhalf_nonneg (EReal.coe_ennreal_nonneg _)
    exact (lt_of_lt_of_le (EReal.bot_lt_coe 0) hnn).ne'
  have h2 : (((1 / 2 : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal)) ≠ ⊥ := by
    have hnn : 0 ≤ ((1 / 2 : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal) :=
      EReal.mul_nonneg hhalf_nonneg (EReal.coe_ennreal_nonneg _)
    exact (lt_of_lt_of_le (EReal.bot_lt_coe 0) hnn).ne'
  have hneg_lt : -(((1 / 2 : ℝ) : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
      ((1 / 2 : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal)) <
      -((((minimalRate J z : ℝ≥0∞) : EReal) - (ε : EReal)) ⊓ ((ε⁻¹ : ℝ) : EReal)) := by
    calc -(((1 / 2 : ℝ) : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
            ((1 / 2 : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal))
        = -(((1 / 2 : ℝ) : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal)) +
            -(((1 / 2 : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal)) := by
          rw [EReal.neg_add (.inl h1) (.inr h2), sub_eq_add_neg]
      _ = ((1 / 2 : ℝ) : EReal) * (-((minimalRate J x : ℝ≥0∞) : EReal)) +
            ((1 / 2 : ℝ) : EReal) * (-((minimalRate J y : ℝ≥0∞) : EReal)) := by
          rw [mul_neg, mul_neg]
      _ ≤ ((1 / 2 : ℝ) : EReal) * J (upperClosure A : Set E) +
            ((1 / 2 : ℝ) : EReal) * J (upperClosure B : Set E) :=
          add_le_add (mul_le_mul_of_nonneg_left hnegA hhalf_nonneg)
            (mul_le_mul_of_nonneg_left hnegB hhalf_nonneg)
      _ ≤ J (upperClosure W : Set E) := hJ_chain
      _ < -((((minimalRate J z : ℝ≥0∞) : EReal) - (ε : EReal)) ⊓ ((ε⁻¹ : ℝ) : EReal)) := hJW
  exact (EReal.neg_lt_neg_iff.mp hneg_lt).le

private lemma minimalRate_dyadic_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Preorder E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    (J : Concentration E) {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hmid : ∀ ⦃A B : Set E⦄, A ∈ U → B ∈ U →
      ((1 / 2 : ℝ) : EReal) * J (upperClosure A : Set E) +
        ((1 / 2 : ℝ) : EReal) * J (upperClosure B : Set E) ≤
      J (((1 / 2 : ℝ) • (upperClosure A : Set E)) +
        ((1 / 2 : ℝ) • (upperClosure B : Set E))))
    (x y : E) :
    ∀ (n k : ℕ), k ≤ 2 ^ n →
      let t : ℝ := (k : ℝ) / (2 : ℝ) ^ n
      ((minimalRate J (t • x + (1 - t) • y) : ℝ≥0∞) : EReal) ≤
        (t : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
          ((1 - t : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal)
  | 0, k, hk => by
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp
  | n + 1, k, hk => by
    intro t
    have hpow_n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hhalf_ereal : (0 : EReal) ≤ ((1 / 2 : ℝ) : EReal) := EReal.coe_nonneg.mpr (by norm_num)
    by_cases hk_le : k ≤ 2 ^ n
    · set s : ℝ := (k : ℝ) / (2 : ℝ) ^ n
      have hs_nn : 0 ≤ s := by positivity
      have h1ms_nn : 0 ≤ 1 - s := by
        have hk_real : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk_le
        rw [sub_nonneg]
        exact (div_le_one hpow_n_pos).mpr hk_real
      have ht_half : (k : ℝ) / (2 : ℝ) ^ (n + 1) = 1 / 2 * s := by
        dsimp [s]; rw [pow_succ]; ring
      have h1t_half : 1 - (k : ℝ) / (2 : ℝ) ^ (n + 1) = 1 / 2 * (1 - s) + 1 / 2 := by
        dsimp [s]; rw [pow_succ]; ring
      have hvec : t • x + (1 - t) • y =
          (1 / 2 : ℝ) • (s • x + (1 - s) • y) + (1 / 2 : ℝ) • y := by
        dsimp only [t]
        rw [ht_half, show 1 - (1 / 2 * s) = 1 / 2 * (1 - s) + 1 / 2 by ring,
          add_smul, smul_add, smul_smul, smul_smul, add_assoc]
      have ih : ((minimalRate J (s • x + (1 - s) • y) : ℝ≥0∞) : EReal) ≤
          (s : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
            ((1 - s : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal) :=
        minimalRate_dyadic_le E_plus hle J hU hmid x y n k hk_le
      have hmid_xy := minimalRate_midpoint_le E_plus hle J hU hmid (s • x + (1 - s) • y) y
      rw [← hvec] at hmid_xy
      have hstep : ((1 / 2 : ℝ) : EReal) * ((minimalRate J (s • x + (1 - s) • y) : ℝ≥0∞) : EReal) +
          ((1 / 2 : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal) ≤
          ((1 / 2 : ℝ) : EReal) * ((s : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
            ((1 - s : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal)) +
          ((1 / 2 : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal) :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih hhalf_ereal) _
      have hcomb : ((1 / 2 : ℝ) : EReal) * ((s : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
            ((1 - s : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal)) +
          ((1 / 2 : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal) =
          (t : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
            ((1 - t : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal) := by
        dsimp only [t]
        rw [EReal.left_distrib_of_nonneg_of_ne_top hhalf_ereal (EReal.coe_ne_top _), add_assoc,
          ← mul_assoc, ← EReal.coe_mul, ← ht_half]
        congr 1
        rw [← mul_assoc, ← EReal.coe_mul,
          ← EReal.right_distrib_of_nonneg
            (EReal.coe_nonneg.mpr (by linarith)) (EReal.coe_nonneg.mpr (by norm_num)),
          ← EReal.coe_add, ← h1t_half]
      exact hmid_xy.trans (hstep.trans_eq hcomb)
    · have hk_ge : 2 ^ n ≤ k := by omega
      set m : ℕ := k - 2 ^ n
      have hm_le : m ≤ 2 ^ n := by omega
      set s : ℝ := (m : ℝ) / (2 : ℝ) ^ n
      have hm_nn : 0 ≤ s := by positivity
      have h1ms_nn : 0 ≤ 1 - s := by
        have hm_real : (m : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hm_le
        rw [sub_nonneg]
        exact (div_le_one hpow_n_pos).mpr hm_real
      have hm_cast : (m : ℝ) = (k : ℝ) - (2 : ℝ) ^ n := by
        have := Nat.cast_sub hk_ge (R := ℝ)
        simpa [m] using this
      have ht_half : (k : ℝ) / (2 : ℝ) ^ (n + 1) = 1 / 2 * s + 1 / 2 := by
        dsimp [s]
        rw [hm_cast, pow_succ]
        field_simp
        ring
      have h1t_half : 1 - (k : ℝ) / (2 : ℝ) ^ (n + 1) = 1 / 2 * (1 - s) := by
        dsimp [s]
        rw [hm_cast, pow_succ]
        field_simp
        ring
      have hvec : t • x + (1 - t) • y =
          (1 / 2 : ℝ) • (s • x + (1 - s) • y) + (1 / 2 : ℝ) • x := by
        dsimp only [t]
        rw [ht_half, show 1 - (1 / 2 * s + 1 / 2) = 1 / 2 * (1 - s) by ring,
          add_smul, smul_add, smul_smul, smul_smul]
        abel
      have ih : ((minimalRate J (s • x + (1 - s) • y) : ℝ≥0∞) : EReal) ≤
          (s : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
            ((1 - s : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal) :=
        minimalRate_dyadic_le E_plus hle J hU hmid x y n m hm_le
      have hmid_xy := minimalRate_midpoint_le E_plus hle J hU hmid (s • x + (1 - s) • y) x
      rw [← hvec] at hmid_xy
      have hstep : ((1 / 2 : ℝ) : EReal) * ((minimalRate J (s • x + (1 - s) • y) : ℝ≥0∞) : EReal) +
          ((1 / 2 : ℝ) : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) ≤
          ((1 / 2 : ℝ) : EReal) * ((s : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
            ((1 - s : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal)) +
          ((1 / 2 : ℝ) : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih hhalf_ereal) _
      have hcomb : ((1 / 2 : ℝ) : EReal) * ((s : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
            ((1 - s : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal)) +
          ((1 / 2 : ℝ) : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) =
          (t : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
            ((1 - t : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal) := by
        dsimp only [t]
        rw [EReal.left_distrib_of_nonneg_of_ne_top hhalf_ereal (EReal.coe_ne_top _),
          add_right_comm, ← mul_assoc, ← EReal.coe_mul, ← mul_assoc, ← EReal.coe_mul, ← h1t_half]
        congr 1
        rw [← EReal.right_distrib_of_nonneg
            (EReal.coe_nonneg.mpr (by linarith)) (EReal.coe_nonneg.mpr (by norm_num)),
          ← EReal.coe_add, ← ht_half]
      exact hmid_xy.trans (hstep.trans_eq hcomb)

private lemma minimalRate_convex_comb_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Preorder E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    (J : Concentration E) {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hmid : ∀ ⦃A B : Set E⦄, A ∈ U → B ∈ U →
      ((1 / 2 : ℝ) : EReal) * J (upperClosure A : Set E) +
        ((1 / 2 : ℝ) : EReal) * J (upperClosure B : Set E) ≤
      J (((1 / 2 : ℝ) • (upperClosure A : Set E)) +
        ((1 / 2 : ℝ) • (upperClosure B : Set E))))
    {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((minimalRate J (a • x + b • y) : ℝ≥0∞) : EReal) ≤
      (a : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
        (b : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal) := by
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  rcases eq_or_lt_of_le (show a ≤ 1 by linarith) with rfl | ha1
  · simp
  rcases eq_or_lt_of_le ha with rfl | ha0
  · simp
  by_cases hx_top : minimalRate J x = ⊤
  · rw [hx_top, EReal.coe_ennreal_top]
    have htop : (a : EReal) * ⊤ +
        ((1 - a : ℝ) : EReal) * ((minimalRate J y : ℝ≥0∞) : EReal) = ⊤ :=
      EReal.coe_mul_add_coe_mul_eq_top ha0 (by linarith) top_ne_bot
        (EReal.coe_ennreal_ne_bot _) (Or.inl rfl)
    rw [htop]
    exact le_top
  by_cases hy_top : minimalRate J y = ⊤
  · rw [hy_top, EReal.coe_ennreal_top]
    have htop : (a : EReal) * ((minimalRate J x : ℝ≥0∞) : EReal) +
        ((1 - a : ℝ) : EReal) * ⊤ = ⊤ :=
      EReal.coe_mul_add_coe_mul_eq_top ha0 (by linarith) (EReal.coe_ennreal_ne_bot _)
        top_ne_bot (Or.inr rfl)
    rw [htop]
    exact le_top
  set rx : ℝ := (minimalRate J x).toReal
  set ry : ℝ := (minimalRate J y).toReal
  have hrx : ((minimalRate J x : ℝ≥0∞) : EReal) = (rx : EReal) := by
    rw [← EReal.coe_ennreal_toReal hx_top]
  have hry : ((minimalRate J y : ℝ≥0∞) : EReal) = (ry : EReal) := by
    rw [← EReal.coe_ennreal_toReal hy_top]
  rw [hrx, hry, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  have hlsc_line : LowerSemicontinuous
      (fun t : ℝ ↦ ((minimalRate J (t • x + (1 - t) • y) : ℝ≥0∞) : EReal)) := by
    have hcont : Continuous (fun t : ℝ ↦ t • x + (1 - t) • y) :=
      (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    exact (minimalRate_lowerSemicontinuous_ereal J).comp hcont
  by_contra hlt
  push Not at hlt
  set M : ℝ := a * rx + (1 - a) * ry
  have hM_lt : (M : EReal) < ((minimalRate J (a • x + (1 - a) • y) : ℝ≥0∞) : EReal) := hlt
  have hex_c : ∃ c : ℝ, M < c ∧
      (c : EReal) < ((minimalRate J (a • x + (1 - a) • y) : ℝ≥0∞) : EReal) := by
    cases hz : minimalRate J (a • x + (1 - a) • y) with
    | top =>
      refine ⟨M + 1, by linarith, ?_⟩
      rw [EReal.coe_ennreal_top]
      exact EReal.coe_lt_top _
    | coe q =>
      rw [hz, EReal.coe_nnreal_eq_coe_real, EReal.coe_lt_coe_iff] at hM_lt
      refine ⟨(M + (q : ℝ)) / 2, by linarith, ?_⟩
      rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_lt_coe_iff]
      linarith
  rcases hex_c with ⟨c, hMc, hcz⟩
  have hopen_t : IsOpen
      {t : ℝ | (c : EReal) < ((minimalRate J (t • x + (1 - t) • y) : ℝ≥0∞) : EReal)} :=
    hlsc_line.isOpen_preimage (c : EReal)
  have hopen_lin : IsOpen {t : ℝ | t * rx + (1 - t) * ry < c} :=
    isOpen_lt ((continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)) continuous_const
  have hopen_I : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo
  set V : Set ℝ :=
    {t : ℝ | (c : EReal) < ((minimalRate J (t • x + (1 - t) • y) : ℝ≥0∞) : EReal)} ∩
      {t : ℝ | t * rx + (1 - t) * ry < c} ∩ Ioo (0 : ℝ) 1
  have hV_open : IsOpen V := (hopen_t.inter hopen_lin).inter hopen_I
  have haV : a ∈ V := ⟨⟨hcz, hMc⟩, ⟨ha0, ha1⟩⟩
  have hdense :=
    TauCeti.dense_setOfPred_eq_add_mul_div_two_pow (a := (0 : ℝ)) (b := 1) zero_le_one
  set V_icc : Set (Icc (0 : ℝ) 1) := Subtype.val ⁻¹' V
  have hV_icc_open : IsOpen V_icc := hV_open.preimage continuous_subtype_val
  have hV_icc_ne : V_icc.Nonempty := ⟨⟨a, ha0.le, ha1.le⟩, haV⟩
  rcases hdense.inter_open_nonempty V_icc hV_icc_open hV_icc_ne with
    ⟨⟨t, ht_icc⟩, htV, n, k, hk, ht_eq⟩
  have ht_val : t = (k : ℝ) / (2 : ℝ) ^ n := by
    rw [zero_add, sub_zero, one_div] at ht_eq
    simpa [div_eq_mul_inv] using ht_eq
  have hdy := minimalRate_dyadic_le E_plus hle J hU hmid x y n k hk
  dsimp only at hdy
  rw [← ht_val, hrx, hry, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hdy
  have ht_lt : (c : EReal) < ((t * rx + (1 - t) * ry : ℝ) : EReal) := lt_of_lt_of_le htV.1.1 hdy
  rw [EReal.coe_lt_coe_iff] at ht_lt
  exact absurd ht_lt (not_lt.mpr htV.1.2.le)

/-- **Lemma 6.1** (`\label{lem:convexRate}`, `main.tex:869–904`): if a concentration `J` satisfies
the midpoint superadditivity
$$\frac{1}{2} J_{{\uparrow}U} + \frac{1}{2} J_{{\uparrow}V} \le
  J_{\frac{1}{2}{\uparrow}U + \frac{1}{2}{\uparrow}V}$$
for all basic open sets $U, V \in \mathcal{U}$, then the epigraph of the minimal rate function
$I_{\min}$ is convex in $E \times \mathbb{R}$. -/
theorem convex_epigraph_minimalRate {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Preorder E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    (J : Concentration E) {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hmid : ∀ ⦃A B : Set E⦄, A ∈ U → B ∈ U →
      ((1 / 2 : ℝ) : EReal) * J (upperClosure A : Set E) +
        ((1 / 2 : ℝ) : EReal) * J (upperClosure B : Set E) ≤
      J (((1 / 2 : ℝ) • (upperClosure A : Set E)) +
        ((1 / 2 : ℝ) • (upperClosure B : Set E)))) :
    Convex ℝ {p : E × ℝ | ((minimalRate J p.1 : ℝ≥0∞) : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  calc ((minimalRate J (a • p.1 + b • q.1) : ℝ≥0∞) : EReal)
      ≤ (a : EReal) * ((minimalRate J p.1 : ℝ≥0∞) : EReal) +
          (b : EReal) * ((minimalRate J q.1 : ℝ≥0∞) : EReal) :=
        minimalRate_convex_comb_le E_plus hle J hU hmid ha hb hab
    _ ≤ (a : EReal) * (p.2 : EReal) + (b : EReal) * (q.2 : EReal) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hp (EReal.coe_nonneg.mpr ha))
          (mul_le_mul_of_nonneg_left hq (EReal.coe_nonneg.mpr hb))
    _ = ((a * p.2 + b * q.2 : ℝ) : EReal) := by
        rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]

/-- Convexity inequality for the `ℝ≥0∞`-valued minimal rate function under the hypothesis of
Lemma 6.1 (`\label{lem:convexRate}`, `main.tex:869–904`). -/
theorem minimalRate_convex_ineq {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Preorder E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    (J : Concentration E) {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hmid : ∀ ⦃A B : Set E⦄, A ∈ U → B ∈ U →
      ((1 / 2 : ℝ) : EReal) * J (upperClosure A : Set E) +
        ((1 / 2 : ℝ) : EReal) * J (upperClosure B : Set E) ≤
      J (((1 / 2 : ℝ) • (upperClosure A : Set E)) +
        ((1 / 2 : ℝ) • (upperClosure B : Set E))))
    {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    minimalRate J (a • x + b • y) ≤
      ENNReal.ofReal a * minimalRate J x + ENNReal.ofReal b * minimalRate J y := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_add, EReal.coe_ennreal_mul,
    EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left ha, max_eq_left hb]
  exact minimalRate_convex_comb_le E_plus hle J hU hmid ha hb hab

/-- Real-valued convexity of `fun x ↦ (minimalRate J x).toReal` on the effective domain
`{x | minimalRate J x ≠ ⊤}` under the hypothesis of Lemma 6.1. -/
theorem convexOn_minimalRate_toReal {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Preorder E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    (J : Concentration E) {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hmid : ∀ ⦃A B : Set E⦄, A ∈ U → B ∈ U →
      ((1 / 2 : ℝ) : EReal) * J (upperClosure A : Set E) +
        ((1 / 2 : ℝ) : EReal) * J (upperClosure B : Set E) ≤
      J (((1 / 2 : ℝ) • (upperClosure A : Set E)) +
        ((1 / 2 : ℝ) • (upperClosure B : Set E)))) :
    ConvexOn ℝ {x : E | minimalRate J x ≠ ⊤} (fun x ↦ (minimalRate J x).toReal) := by
  have hconv := TauCeti.convexOn_toReal
    (convex_epigraph_minimalRate E_plus hle J hU hmid)
    (fun _ ↦ EReal.coe_ennreal_ne_bot _)
  have hdom : {x : E | ((minimalRate J x : ℝ≥0∞) : EReal) ≠ ⊤} =
      {x : E | minimalRate J x ≠ ⊤} := by
    ext x
    simp [EReal.coe_ennreal_eq_top_iff]
  rw [hdom] at hconv
  simpa only [EReal.toReal_coe_ennreal] using hconv

end Lemma6_1

section DualConeAndConjugate

/-- The positive dual cone $E_+^* := \{\mu \in E^* \colon \mu(x) \ge 0\text{ for all }x \in E_+\}$
(`main.tex:905`). -/
def dualCone (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (E_plus : Set E) : Set (E →L[ℝ] ℝ) :=
  {μ : E →L[ℝ] ℝ | ∀ x ∈ E_plus, 0 ≤ μ x}

@[simp]
lemma mem_dualCone_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {E_plus : Set E} {μ : E →L[ℝ] ℝ} :
    μ ∈ dualCone E E_plus ↔ ∀ x ∈ E_plus, 0 ≤ μ x :=
  Iff.rfl

/-- The canonical evaluation bilinear pairing $E \times E^* \to \mathbb{R}$,
$(x, \mu) \mapsto \mu(x)$. -/
def evalPairing (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    E →ₗ[ℝ] (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x (μ : E →L[ℝ] ℝ) ↦ μ x)
    (fun _ _ μ ↦ map_add μ _ _)
    (fun _ _ μ ↦ map_smul μ _ _)
    (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)

@[simp]
lemma evalPairing_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (x : E) (μ : E →L[ℝ] ℝ) :
    evalPairing E x μ = μ x := by
  simp [evalPairing]

/-- The convex conjugate $I^*(\mu) := \sup_{x \in E} \{\mu(x) - I(x)\}$ of a rate function
$I : E \to [0, \infty]$ (`main.tex:906`), expressed directly via `TauCeti.fenchelConjugate`. -/
noncomputable def rateConjugate {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (I : E → ℝ≥0∞) (μ : E →L[ℝ] ℝ) : EReal :=
  TauCeti.fenchelConjugate (evalPairing E) (fun x ↦ (I x : EReal)) μ

/-- Unfolded supremum formula $I^*(\mu) = \sup_{x \in E} \{\mu(x) - I(x)\}$ (`main.tex:906`). -/
theorem rateConjugate_eq_iSup {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (I : E → ℝ≥0∞) (μ : E →L[ℝ] ℝ) :
    rateConjugate I μ = ⨆ x : E, ((μ x : EReal) - (I x : EReal)) := by
  rw [rateConjugate, TauCeti.fenchelConjugate_apply]
  simp only [evalPairing_apply]

/-- If $I$ is proper (`∃ x₀, I x₀ ≠ ⊤`) and increasing with respect to the preorder induced by the
convex cone `E_plus`, then $I^*(\mu) = \infty$ whenever $\mu \notin E_+^*$ (`main.tex:922–927`). -/
theorem rateConjugate_eq_top_of_notMem_dualCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Preorder E] (E_plus : ConvexCone ℝ E)
    (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {I : E → ℝ≥0∞} (hx₀ : ∃ x₀ : E, I x₀ ≠ ⊤) (hI : Monotone I)
    {μ : E →L[ℝ] ℝ} (hμ : μ ∉ dualCone E (E_plus : Set E)) :
    rateConjugate I μ = ⊤ := by
  rw [mem_dualCone_iff] at hμ
  push Not at hμ
  rcases hμ with ⟨p, hp, hμp⟩
  rcases hx₀ with ⟨x₀, hx₀⟩
  rw [rateConjugate_eq_iSup, eq_top_iff, ← EReal.ge_of_forall_gt_iff_ge]
  intro z _
  set M : ℝ := (I x₀).toReal
  have hI_x₀ : (I x₀ : EReal) = (M : EReal) := (EReal.coe_ennreal_toReal hx₀).symm
  have hneg : 0 < -(μ p) := neg_pos.mpr hμp
  set lam : ℝ := max 1 ((z - μ x₀ + M + 1) / (-(μ p)))
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlam_ge : (z - μ x₀ + M + 1) / (-(μ p)) ≤ lam := le_max_right _ _
  have hle_x₀ : x₀ - lam • p ≤ x₀ := by
    rw [hle]
    have hdiff : x₀ - (x₀ - lam • p) = lam • p := by abel
    rw [hdiff]
    exact E_plus.smul_mem hlam hp
  have hI_le : (I (x₀ - lam • p) : EReal) ≤ (M : EReal) := by
    rw [← hI_x₀, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact hI hle_x₀
  have hμ_val : μ (x₀ - lam • p) = μ x₀ + lam * (-(μ p)) := by
    rw [map_sub, map_smul, smul_eq_mul]
    ring
  have hbound : (z : EReal) ≤ (μ (x₀ - lam • p) : EReal) - (I (x₀ - lam • p) : EReal) := by
    have hmul : z - μ x₀ + M + 1 ≤ lam * (-(μ p)) := (div_le_iff₀ hneg).mp hlam_ge
    have hz_le : z ≤ μ (x₀ - lam • p) - M := by rw [hμ_val]; linarith
    calc (z : EReal) ≤ ((μ (x₀ - lam • p) - M : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hz_le
      _ = (μ (x₀ - lam • p) : EReal) - (M : EReal) := EReal.coe_sub _ _
      _ ≤ (μ (x₀ - lam • p) : EReal) - (I (x₀ - lam • p) : EReal) :=
          ereal_sub_le_sub_left' hI_le
  exact hbound.trans (le_iSup (fun x : E ↦ (μ x : EReal) - (I x : EReal)) (x₀ - lam • p))

end DualConeAndConjugate

section Prop6_2_and_Cor6_3

private lemma isIncLsc_of_mem_dualCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Preorder E] {E_plus : Set E}
    (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ E_plus)
    {μ : E →L[ℝ] ℝ} (hμ : μ ∈ dualCone E E_plus) :
    IsIncLsc (fun x : E ↦ (μ x : EReal)) := by
  rw [isIncLsc_iff]
  refine ⟨fun x y hxy ↦ ?_, (continuous_coe_real_ereal.comp μ.continuous).lowerSemicontinuous,
    fun _ ↦ EReal.coe_ne_top _⟩
  rw [EReal.coe_le_coe_iff]
  have hsub : 0 ≤ μ (y - x) := hμ (y - x) ((hle x y).mp hxy)
  rw [map_sub] at hsub
  linarith

/-- **Proposition 6.2** (`\label{prop:conI}`, `main.tex:908–932`):
if $I_{\min}$ is convex and $I_{\min}^*(\mu) \ge \phi_J(\mu)$ for every $\mu \in E_+^*$, then
$$I_{\min}(x) = \sup_{\mu \in E_+^*} \{\mu(x) - \phi_J(\mu)\} \quad \text{for all } x \in E.$$ -/
theorem minimalRate_eq_iSup_dualCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [Preorder E] (E_plus : ConvexCone ℝ E)
    (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    (J : Concentration E)
    (hconv : Convex ℝ {p : E × ℝ | ((minimalRate J p.1 : ℝ≥0∞) : EReal) ≤ (p.2 : EReal)})
    (hconj : ∀ μ ∈ dualCone E (E_plus : Set E),
      maxitiveIntegral J (fun x ↦ (μ x : EReal)) ≤ rateConjugate (minimalRate J) μ)
    (x : E) :
    ((minimalRate J x : ℝ≥0∞) : EReal) =
      ⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E (E_plus : Set E)),
        ((μ x : EReal) - maxitiveIntegral J (fun y ↦ (μ y : EReal))) := by
  have h0_mem : (0 : E →L[ℝ] ℝ) ∈ dualCone E (E_plus : Set E) := fun _ _ ↦ by simp
  have hproper : ∃ x₀ : E, minimalRate J x₀ ≠ ⊤ := by
    by_contra hall
    push Not at hall
    have hconj0 : rateConjugate (minimalRate J) (0 : E →L[ℝ] ℝ) = ⊥ := by
      rw [rateConjugate, TauCeti.fenchelConjugate_eq_bot_iff]
      intro y
      rw [hall y, EReal.coe_ennreal_top]
    have hphi0 : maxitiveIntegral J (fun y : E ↦ ((0 : E →L[ℝ] ℝ) y : EReal)) = 0 := by
      have hfn : (fun y : E ↦ ((0 : E →L[ℝ] ℝ) y : EReal)) = fun _ : E ↦ (0 : EReal) := by
        ext y
        simp
      rw [hfn, maxitiveIntegral_zero_const J]
    have hle0 := hconj 0 h0_mem
    rw [hphi0, hconj0] at hle0
    exact absurd hle0 (not_le.mpr (EReal.bot_lt_coe 0))
  have hFM : TauCeti.fenchelConjugate (evalPairing E).flip
      (TauCeti.fenchelConjugate (evalPairing E) (fun y ↦ ((minimalRate J y : ℝ≥0∞) : EReal))) =
      fun y ↦ ((minimalRate J y : ℝ≥0∞) : EReal) :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
      (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩) hconv (minimalRate_lowerSemicontinuous_ereal J)
      (fun _ ↦ EReal.coe_ennreal_ne_bot _)
  have hdual_rep : ((minimalRate J x : ℝ≥0∞) : EReal) =
      ⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E (E_plus : Set E)),
        ((μ x : EReal) - rateConjugate (minimalRate J) μ) := by
    have hx_eq := congr_fun hFM x
    rw [← hx_eq, TauCeti.fenchelConjugate_apply]
    simp only [LinearMap.flip_apply, evalPairing_apply]
    apply le_antisymm
    · refine iSup_le fun μ ↦ ?_
      by_cases hμ : μ ∈ dualCone E (E_plus : Set E)
      · exact le_iSup_of_le μ (le_iSup (fun _ ↦ (μ x : EReal) - rateConjugate (minimalRate J) μ) hμ)
      · have htop : rateConjugate (minimalRate J) μ = ⊤ :=
          rateConjugate_eq_top_of_notMem_dualCone E_plus hle hproper (minimalRate_monotone' J) hμ
        change (μ x : EReal) - rateConjugate (minimalRate J) μ ≤ _
        rw [htop, EReal.sub_top]
        exact bot_le
    · refine iSup_le fun μ ↦ iSup_le fun _ ↦ ?_
      exact le_iSup (fun ν : E →L[ℝ] ℝ ↦ (ν x : EReal) - rateConjugate (minimalRate J) ν) μ
  apply le_antisymm
  · rw [hdual_rep]
    refine iSup_le fun μ ↦ iSup_le fun hμ ↦ ?_
    refine le_iSup_of_le μ (le_iSup_of_le hμ ?_)
    exact ereal_sub_le_sub_left' (hconj μ hμ)
  · refine iSup_le fun μ ↦ iSup_le fun hμ ↦ ?_
    exact le_minimalRate_of_isIncLsc' J (isIncLsc_of_mem_dualCone hle hμ) x

private lemma minimalRate_eq_of_satisfiesMLDP {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [Preorder E] {E_plus : Set E}
    (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ E_plus)
    {J : Concentration E} {I : E → ℝ≥0∞}
    (hLDP : SatisfiesMLDP J I) (hI_mono : Monotone I) (hI_lsc : LowerSemicontinuous I) :
    I = minimalRate J := by
  funext x
  apply le_antisymm
  · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, ← EReal.ge_of_forall_gt_iff_ge]
    intro r hr
    by_cases hr_neg : r ≤ 0
    · exact (EReal.coe_le_coe_iff.mpr hr_neg).trans (EReal.coe_ennreal_nonneg _)
    have hr_pos : 0 < r := not_le.mp hr_neg
    set r_enn : ℝ≥0∞ := ENNReal.ofReal r
    have hr_enn : (r_enn : EReal) < (I x : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr_pos.le]
      exact hr
    rw [EReal.coe_ennreal_lt_coe_ennreal_iff] at hr_enn
    have hO_open : IsOpen {z : E | r_enn < I z} := hI_lsc.isOpen_preimage r_enn
    have hxO : x ∈ {z : E | r_enn < I z} := hr_enn
    have hV_mem : (fun z : E ↦ x + z) ⁻¹' {z : E | r_enn < I z} ∈ 𝓝 (0 : E) := by
      have hpre_open : IsOpen ((fun z : E ↦ x + z) ⁻¹' {z : E | r_enn < I z}) :=
        hO_open.preimage (continuous_const.add continuous_id)
      exact hpre_open.mem_nhds (by simpa using hxO)
    rcases exists_open_nhds_zero_add_subset hV_mem with ⟨W, hW_open, h0W, hWW⟩
    set U : Set E := (fun z : E ↦ z - x) ⁻¹' W
    have hU_open : IsOpen U := hW_open.preimage (continuous_id.sub continuous_const)
    have hxU : x ∈ U := by simpa [U] using h0W
    set C : Set E := closure (upperClosure U : Set E)
    have hC_closed : IsClosed C := isClosed_closure
    have hC_upper : IsUpperSet C := by
      intro y z hyz hy
      rw [mem_closure_iff_nhds_zero] at hy ⊢
      intro N hN
      rcases hy N hN with ⟨u, hu, huy⟩
      refine ⟨u + (z - y), ?_, ?_⟩
      · rcases mem_upperClosure.mp hu with ⟨a, haU, hau⟩
        refine mem_upperClosure.mpr ⟨a, haU, hau.trans ?_⟩
        rw [hle]
        simpa [add_sub_cancel_left] using (hle y z).mp hyz
      · have heq : u + (z - y) - z = u - y := by abel
        rwa [heq]
    have hC_sub : C ⊆ {z : E | r_enn < I z} := by
      intro z hz
      rw [mem_closure_iff_nhds_zero] at hz
      have hW_neg_nhds : (-W : Set E) ∈ 𝓝 (0 : E) := by
        simpa using hW_open.neg.mem_nhds (by simpa using h0W)
      rcases hz (-W) hW_neg_nhds with ⟨u, hu, huz⟩
      rcases mem_upperClosure.mp hu with ⟨a, haU, hau⟩
      have hax : a - x ∈ W := haU
      have hzu : z - u ∈ W := by
        rw [Set.mem_neg] at huz
        simpa [neg_sub] using huz
      have hsum_mem : (a - x) + (z - u) ∈ W + W := Set.add_mem_add hax hzu
      have h_le_z : x + ((a - x) + (z - u)) ≤ z := by
        have hdiff : z - (x + ((a - x) + (z - u))) = u - a := by abel
        rw [hle, hdiff]
        exact (hle a u).mp hau
      have h_r_lt : r_enn < I (x + ((a - x) + (z - u))) := hWW hsum_mem
      exact lt_of_lt_of_le h_r_lt (hI_mono h_le_z)
    have h_inf_ge : r_enn ≤ ⨅ z ∈ C, I z :=
      le_iInf fun z ↦ le_iInf fun hz ↦ le_of_lt (hC_sub hz)
    have hC_isCU : IsClosedUpper C := isClosedUpper_iff.mpr ⟨hC_closed, hC_upper⟩
    have hJC := (satisfiesMLDP_iff.mp hLDP).2 hC_isCU
    have h_neg_r : -((minimalRate J x : ℝ≥0∞) : EReal) ≤ J (upperClosure U : Set E) := by
      have hupU := isOpenUpper_upperClosure_of_isOpen hle hU_open
      have hle_min := le_minimalRate_of_isIncLsc' J (isIncLsc_negInfIndicator_of_isOpenUpper hupU) x
      rw [negInfIndicator_of_mem (subset_upperClosure hxU),
        ← concentration_eq_maxitiveIntegral_negInfIndicator' J hupU, zero_sub] at hle_min
      exact EReal.neg_le.mp hle_min
    have hJ_le : -((minimalRate J x : ℝ≥0∞) : EReal) ≤ -((r_enn : ℝ≥0∞) : EReal) := by
      calc -((minimalRate J x : ℝ≥0∞) : EReal)
          ≤ J (upperClosure U : Set E) := h_neg_r
        _ ≤ J C := J.mono (isOpenUpper_upperClosure_of_isOpen hle hU_open).isOpenOrClosedUpper
            hC_isCU.isOpenOrClosedUpper subset_closure
        _ ≤ -((⨅ z ∈ C, I z : ℝ≥0∞) : EReal) := hJC
        _ ≤ -((r_enn : ℝ≥0∞) : EReal) :=
            EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h_inf_ge)
    have hr_le_min : (r_enn : EReal) ≤ ((minimalRate J x : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.mp hJ_le
    rwa [EReal.coe_ennreal_ofReal, max_eq_left hr_pos.le] at hr_le_min
  · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, minimalRate_coe_eq_iSup']
    refine iSup_le fun f ↦ iSup_le fun hf ↦ ?_
    have hf' := isIncLsc_iff.mp hf
    cases hfx : f x with
    | top => exact absurd hfx (hf'.2.2 x)
    | bot => simp
    | coe r =>
      have h_est : (r : EReal) + -(I x : EReal) ≤ maxitiveIntegral J f := by
        refine ereal_le_of_forall_sub_pos_add_le' fun ε hε ↦ ?_
        set O : Set E := {y : E | ((r - ε : ℝ) : EReal) < f y}
        have hO_upper : IsOpenUpper O := hf.isOpenUpper_gt' (r - ε)
        have hxO : x ∈ O := by
          simp only [O, Set.mem_ofPred_eq, hfx, EReal.coe_lt_coe_iff]
          linarith
        have hJO := (satisfiesMLDP_iff.mp hLDP).1 hO_upper
        have h_inf_le : ((⨅ y ∈ O, I y : ℝ≥0∞) : EReal) ≤ (I x : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf₂_le x hxO)
        calc ((r - ε : ℝ) : EReal) + -(I x : EReal)
            ≤ ((r - ε : ℝ) : EReal) + -((⨅ y ∈ O, I y : ℝ≥0∞) : EReal) :=
              add_le_add_right (EReal.neg_le_neg_iff.mpr h_inf_le) _
          _ ≤ ((r - ε : ℝ) : EReal) + J O := add_le_add_right hJO _
          _ ≤ maxitiveIntegral J f := by
              rw [maxitiveIntegral_of_isIncLsc J hf]
              exact le_iSup (fun c : ℝ ↦ (c : EReal) + J {y : E | (c : EReal) < f y}) (r - ε)
      have h_swap := ereal_sub_swap_of_ne_top' (EReal.coe_ne_top r) h_est
      rwa [neg_neg] at h_swap

/-- **Corollary 6.3** (`main.tex:935–942`): if a concentration `J` satisfies the monotone large
deviation principle (`SatisfiesMLDP J I`) with a rate function `I : E → [0, ∞]` that is convex,
increasing, and lower semicontinuous, then
$$I(x) = \sup_{\mu \in E_+^*} \{\mu(x) - \phi_J(\mu)\} \quad \text{for all } x \in E.$$ -/
theorem eq_iSup_dualCone_of_satisfiesMLDP {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [Preorder E] (E_plus : ConvexCone ℝ E)
    (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {J : Concentration E} {I : E → ℝ≥0∞}
    (hLDP : SatisfiesMLDP J I)
    (hI_conv : Convex ℝ {p : E × ℝ | ((I p.1 : ℝ≥0∞) : EReal) ≤ (p.2 : EReal)})
    (hI_mono : Monotone I)
    (hI_lsc : LowerSemicontinuous I)
    (x : E) :
    ((I x : ℝ≥0∞) : EReal) =
      ⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E (E_plus : Set E)),
        ((μ x : EReal) - maxitiveIntegral J (fun y ↦ (μ y : EReal))) := by
  have hI_eq : I = minimalRate J := minimalRate_eq_of_satisfiesMLDP hle hLDP hI_mono hI_lsc
  have hconv_min : Convex ℝ {p : E × ℝ | ((minimalRate J p.1 : ℝ≥0∞) : EReal) ≤ (p.2 : EReal)} :=
    hI_eq ▸ hI_conv
  have hconj : ∀ μ ∈ dualCone E (E_plus : Set E),
      maxitiveIntegral J (fun y ↦ (μ y : EReal)) ≤ rateConjugate (minimalRate J) μ := by
    intro μ hμ
    rw [maxitiveIntegral_of_isIncLsc J (isIncLsc_of_mem_dualCone hle hμ)]
    refine iSup_le fun c ↦ ?_
    set C : Set E := {y : E | (c : EReal) ≤ (μ y : EReal)}
    have hC_closed : IsClosed C := by
      change IsClosed ((fun y ↦ (μ y : EReal)) ⁻¹' Ici (c : EReal))
      exact isClosed_Ici.preimage (continuous_coe_real_ereal.comp μ.continuous)
    have hC_upper : IsUpperSet C := by
      intro y z hyz hy
      exact le_trans hy ((isIncLsc_iff.mp (isIncLsc_of_mem_dualCone hle hμ)).1 hyz)
    have hC_isCU : IsClosedUpper C := isClosedUpper_iff.mpr ⟨hC_closed, hC_upper⟩
    have hsub : {y : E | (c : EReal) < (μ y : EReal)} ⊆ C :=
      fun _ hy ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hy))
    have hO_upper : IsOpenUpper {y : E | (c : EReal) < (μ y : EReal)} :=
      (isIncLsc_of_mem_dualCone hle hμ).isOpenUpper_gt' c
    have hJC := (satisfiesMLDP_iff.mp hLDP).2 hC_isCU
    have hJ_le : J {y : E | (c : EReal) < (μ y : EReal)} ≤
        -((⨅ y ∈ C, minimalRate J y : ℝ≥0∞) : EReal) := by
      calc J {y : E | (c : EReal) < (μ y : EReal)}
          ≤ J C := J.mono hO_upper.isOpenOrClosedUpper hC_isCU.isOpenOrClosedUpper hsub
        _ ≤ -((⨅ y ∈ C, I y : ℝ≥0∞) : EReal) := hJC
        _ = -((⨅ y ∈ C, minimalRate J y : ℝ≥0∞) : EReal) := by rw [hI_eq]
    have hsup_eq : (c : EReal) + -((⨅ y ∈ C, minimalRate J y : ℝ≥0∞) : EReal) ≤
        rateConjugate (minimalRate J) μ := by
      set S : EReal := rateConjugate (minimalRate J) μ
      have h_all : ∀ y ∈ C, (c : EReal) + -S ≤ (minimalRate J y : EReal) := by
        intro y hy
        have h_conj_y : (c : EReal) + -((minimalRate J y : ℝ≥0∞) : EReal) ≤ S := by
          calc (c : EReal) + -((minimalRate J y : ℝ≥0∞) : EReal)
              ≤ (μ y : EReal) + -((minimalRate J y : ℝ≥0∞) : EReal) := add_le_add_left hy _
            _ = (μ y : EReal) - (minimalRate J y : EReal) := (sub_eq_add_neg _ _).symm
            _ ≤ S := by
                rw [show S = rateConjugate (minimalRate J) μ from rfl, rateConjugate_eq_iSup]
                exact le_iSup (fun z : E ↦ (μ z : EReal) - (minimalRate J z : EReal)) y
        have h_sw := ereal_sub_swap_of_ne_top' (EReal.coe_ne_top c) h_conj_y
        simpa [sub_eq_add_neg] using h_sw
      have h_le_inf : (c : EReal) + -S ≤ ((⨅ y ∈ C, minimalRate J y : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_iInf]
        refine le_iInf fun y ↦ ?_
        rw [EReal.coe_ennreal_iInf]
        exact le_iInf fun hy ↦ h_all y hy
      have h_sw2 := ereal_sub_swap_of_ne_top' (EReal.coe_ne_top c) h_le_inf
      rw [sub_eq_add_neg] at h_sw2
      simpa [neg_neg] using h_sw2
    exact (add_le_add_right hJ_le (c : EReal)).trans hsup_eq
  rw [hI_eq]
  exact minimalRate_eq_iSup_dualCone E_plus hle J hconv_min hconj x

end Prop6_2_and_Cor6_3

end Papers.arxiv_2103_15102
