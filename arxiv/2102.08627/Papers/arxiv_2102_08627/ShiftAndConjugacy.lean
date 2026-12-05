/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2102_08627.AlternateBase

import Mathlib.MeasureTheory.Function.Floor

/-!
# Greedy–Lazy Conjugacy and Alternate-Base $\boldsymbol{\beta}$-Shift

Formalizes Sections 5 (`Section : IsoGreedyLazy`) and 6 (`Section : Shift`) of
É. Charlier, C. Cisternino, and K. Dajani, *Dynamical behavior of alternate base expansions*
(`arXiv:2102.08627v1`), building on `Papers.«arxiv-2102.08627».AlternateBase`:

1. **Greedy–lazy conjugacy and digit reflection**: `Papers.«arxiv-2102.08627».altConjMap`,
   `Papers.«arxiv-2102.08627».altConjMeasurableEquiv`,
   `Papers.«arxiv-2102.08627».altConjCoreMeasurableEquiv`,
   `Papers.«arxiv-2102.08627».altConjMap_comp_extAltBetaMap`, and the greedy–lazy digit reflection
   formulas
   `Papers.«arxiv-2102.08627».lazyAltDigit_sub_eq_ceil_sub_one_sub_greedyDigit` and
   `Papers.«arxiv-2102.08627».greedyDigit_sub_eq_ceil_sub_one_sub_lazyAltDigit`.
2. **Prefix distance, cylinder $\sigma$-algebra, and word shift**:
   `Papers.«arxiv-2102.08627».wordShift`,
   `Papers.«arxiv-2102.08627».prefixCylinder`, `Papers.«arxiv-2102.08627».prefixDist`, the
   topological bridge
   `Papers.«arxiv-2102.08627».mem_closure_iff_prefixDist`, and
   `Papers.«arxiv-2102.08627».generateFrom_prefixCylinder_eq_pi`.
3. **Alternate-base $\boldsymbol{\beta}$-shift, coding map, and decoding map**:
   `Papers.«arxiv-2102.08627».maxCeil`, `Papers.«arxiv-2102.08627».greedyAltWordShift`,
   `Papers.«arxiv-2102.08627».greedyAltExpSetShift`,
   `Papers.«arxiv-2102.08627».altShiftSetShift`,
   `Papers.«arxiv-2102.08627».wordShift_mem_altShiftSetShift_succ`,
   `Papers.«arxiv-2102.08627».altShiftDomain`, `Papers.«arxiv-2102.08627».altShiftMap`,
   `Papers.«arxiv-2102.08627».altCodingMap`,
   `Papers.«arxiv-2102.08627».altDecodeMap`, and
   `Papers.«arxiv-2102.08627».not_surjOn_altCodingMap`.
4. **Lazy $\boldsymbol{\beta}$-shift and reflection isomorphism**:
   `Papers.«arxiv-2102.08627».lazyAltWordShift`,
   `Papers.«arxiv-2102.08627».lazyAltExpSetShift`, `Papers.«arxiv-2102.08627».lazyAltShiftSetShift`,
   `Papers.«arxiv-2102.08627».lazyAltShiftDomain`, `Papers.«arxiv-2102.08627».altShiftReflect`,
   `Papers.«arxiv-2102.08627».altShiftReflectHomeomorph`,
   `Papers.«arxiv-2102.08627».altShiftReflectMeasurableEquiv`,
   `Papers.«arxiv-2102.08627».altShiftReflect_comp_altShiftMap`, and
   `Papers.«arxiv-2102.08627».altShiftReflect_comp_altCodingMap_comp_altConjMap`.

## Main declarations

- `Papers.«arxiv-2102.08627».altConjMap`,
  `Papers.«arxiv-2102.08627».bijOn_altConjMap_extGreedyAltDomain`,
  `Papers.«arxiv-2102.08627».bijOn_altConjMap_greedyAltDomain`,
  `Papers.«arxiv-2102.08627».altConjMeasurableEquiv`,
  `Papers.«arxiv-2102.08627».altConjCoreMeasurableEquiv`,
  `Papers.«arxiv-2102.08627».altConjMap_comp_extAltBetaMap`,
  `Papers.«arxiv-2102.08627».altConjMap_comp_extAltBetaMap_iterate`,
  `Papers.«arxiv-2102.08627».lazyAltDigit_sub_eq_ceil_sub_one_sub_greedyDigit`,
  `Papers.«arxiv-2102.08627».greedyDigit_sub_eq_ceil_sub_one_sub_lazyAltDigit`.
- `Papers.«arxiv-2102.08627».wordShift`, `Papers.«arxiv-2102.08627».prefixCylinder`,
  `Papers.«arxiv-2102.08627».prefixDist`,
  `Papers.«arxiv-2102.08627».mem_closure_iff_prefixDist`,
  `Papers.«arxiv-2102.08627».generateFrom_prefixCylinder_eq_pi`.
- `Papers.«arxiv-2102.08627».maxCeil`, `Papers.«arxiv-2102.08627».greedyAltWordShift`,
  `Papers.«arxiv-2102.08627».greedyAltExpSetShift`,
  `Papers.«arxiv-2102.08627».altShiftSetShift`,
  `Papers.«arxiv-2102.08627».wordShift_mem_altShiftSetShift_succ`,
  `Papers.«arxiv-2102.08627».altShiftDomain`, `Papers.«arxiv-2102.08627».altShiftMap`,
  `Papers.«arxiv-2102.08627».altCodingMap`,
  `Papers.«arxiv-2102.08627».mapsTo_altCodingMap`, `Papers.«arxiv-2102.08627».injOn_altCodingMap`,
  `Papers.«arxiv-2102.08627».measurable_altCodingMap`,
  `Papers.«arxiv-2102.08627».altCodingMap_comp_altBetaMap`,
  `Papers.«arxiv-2102.08627».altDecodeMap`, `Papers.«arxiv-2102.08627».continuous_altDecodeMap`,
  `Papers.«arxiv-2102.08627».altDecodeMap_comp_altCodingMap`,
  `Papers.«arxiv-2102.08627».not_surjOn_altCodingMap`.
- `Papers.«arxiv-2102.08627».lazyAltWordShift`, `Papers.«arxiv-2102.08627».lazyAltExpSetShift`,
  `Papers.«arxiv-2102.08627».lazyAltShiftSetShift`, `Papers.«arxiv-2102.08627».lazyAltShiftDomain`,
  `Papers.«arxiv-2102.08627».altShiftReflect`,
  `Papers.«arxiv-2102.08627».altShiftReflectHomeomorph`,
  `Papers.«arxiv-2102.08627».altShiftReflectMeasurableEquiv`,
  `Papers.«arxiv-2102.08627».altShiftReflect_comp_altShiftMap`,
  `Papers.«arxiv-2102.08627».altShiftReflect_comp_altCodingMap_comp_altConjMap`.

## Source correspondence

Corresponds to `Charlier-Cisternino-Dajani.tex`:
- Section 5 (`Section : IsoGreedyLazy`, `Eq : IsoGreedyLazy`, `Thm : IsomorphismLazy`,
  `Rem : chiffres-lazy`): `altConjMap`, `altConjMeasurableEquiv`,
  `altConjCoreMeasurableEquiv`, `altConjMap_comp_extAltBetaMap`,
  `lazyAltDigit_sub_eq_ceil_sub_one_sub_greedyDigit`,
  `greedyDigit_sub_eq_ceil_sub_one_sub_lazyAltDigit`.
- Section 6 (`Section : Shift`, `Lem : SbetaShift`, `Thm : AlternateBaseIsomorphism`,
  non-surjectivity remark line 1534, and lazy-shift remark lines 1546–1573): `wordShift`,
  `prefixCylinder`, `prefixDist`, `mem_closure_iff_prefixDist`,
  `generateFrom_prefixCylinder_eq_pi`, `maxCeil`, `greedyAltWordShift`,
  `greedyAltExpSetShift`, `altShiftSetShift`, `wordShift_mem_altShiftSetShift_succ`,
  `altShiftDomain`, `altShiftMap`, `altCodingMap`, `altDecodeMap`,
  `not_surjOn_altCodingMap`, `lazyAltWordShift`, `lazyAltExpSetShift`,
  `lazyAltShiftSetShift`, `lazyAltShiftDomain`, `altShiftReflect`,
  `altShiftReflectHomeomorph`, `altShiftReflectMeasurableEquiv`,
  `altShiftReflect_comp_altShiftMap`,
  `altShiftReflect_comp_altCodingMap_comp_altConjMap`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_08627

open Dynamics

section ProductHelpers
open Filter Set Topology

private lemma measurable_of_fin_prod {p : ℕ} {α : Type*} [MeasurableSpace α]
    (f : Fin p × ℝ → α) (hf : ∀ i : Fin p, Measurable fun x : ℝ ↦ f (i, x)) : Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ ((fun x ↦ f (i, x)) ⁻¹' s) := by
    ext ⟨i, x⟩; simp
  rw [heq]; exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hf i hs)

private lemma continuous_of_fin_prod {p : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Fin p × X → Y) (hf : ∀ i : Fin p, Continuous fun x : X ↦ f (i, x)) : Continuous f := by
  rw [continuous_iff_continuousAt]; rintro ⟨i, x⟩
  have hmem : ({i} : Set (Fin p)) ×ˢ univ ∈ nhds (i, x) :=
    prod_mem_nhds ((isOpen_discrete _).mem_nhds rfl) univ_mem
  refine ((hf i).continuousAt.comp continuous_snd.continuousAt).congr ?_
  filter_upwards [hmem] with z hz
  have hzi : z.1 = i := hz.1; cases z; dsimp only at hzi ⊢; rw [hzi]; rfl
end ProductHelpers

section GreedyLazyConjugacy
open Filter Set
variable {p : ℕ} [NeZero p]

private lemma shiftBase_succ_fin (β : Fin p → ℝ) (i : Fin p) :
    shiftBase β (i + 1).1 = shiftBase β (i.1 + 1) := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, shiftBase_mod]

private lemma ceil_sub_mul_eq_sub_floor {b y : ℝ} (hb : 0 < b) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Nat.ceil (((Nat.ceil b - 1 : ℕ) : ℝ) - b * y) = (Nat.ceil b - 1) - Nat.floor (b * y) := by
  have hby0 : 0 ≤ b * y := mul_nonneg hb.le hy0
  have hfl_lt : Nat.floor (b * y) < Nat.ceil b :=
    Nat.lt_ceil.mpr ((Nat.floor_le hby0).trans_lt (mul_lt_of_lt_one_right hb hy1))
  have hcpos : 0 < Nat.ceil b := Nat.ceil_pos.mpr hb
  have hle_c : Nat.floor (b * y) ≤ Nat.ceil b - 1 := by omega
  set c : ℕ := Nat.ceil b - 1; set d : ℕ := Nat.floor (b * y)
  have hcast : ((c - d : ℕ) : ℝ) = (c : ℝ) - (d : ℝ) := Nat.cast_sub hle_c
  have hupper : (c : ℝ) - b * y ≤ ((c - d : ℕ) : ℝ) := by rw [hcast]; linarith [Nat.floor_le hby0]
  by_cases hcd : c - d = 0
  · rw [hcd]; exact Nat.ceil_eq_zero.mpr (by simpa [hcd] using hupper)
  · refine le_antisymm (Nat.ceil_le.mpr hupper) ?_
    rw [show c - d = (c - d - 1) + 1 by omega, Nat.add_one_le_iff, Nat.lt_ceil]
    rw [Nat.cast_sub (by omega), Nat.cast_one, hcast]; linarith [Nat.lt_floor_add_one (b * y)]

/-- The greedy–lazy conjugacy map
$\phi_{\boldsymbol{\beta}}(i, x) = (i, x_{\boldsymbol{\beta}^{(i)}} - x)$. -/
noncomputable def altConjMap (β : Fin p → ℝ) (z : Fin p × ℝ) : Fin p × ℝ :=
  (z.1, altMaxValue (shiftBase β z.1.1) - z.2)

lemma altConjMap_def (β : Fin p → ℝ) (z : Fin p × ℝ) :
    altConjMap β z = (z.1, altMaxValue (shiftBase β z.1.1) - z.2) := rfl
@[simp, grind =] lemma altConjMap_apply (β : Fin p → ℝ) (i : Fin p) (x : ℝ) :
    altConjMap β (i, x) = (i, altMaxValue (shiftBase β i.1) - x) := rfl
@[simp, grind =] lemma altConjMap_altConjMap (β : Fin p → ℝ) (z : Fin p × ℝ) :
    altConjMap β (altConjMap β z) = z := by
  rcases z with ⟨i, x⟩; simp only [altConjMap_apply, sub_sub_cancel]

/-- `altConjMap β` is continuous on `Fin p × ℝ`. -/
theorem continuous_altConjMap (β : Fin p → ℝ) : Continuous (altConjMap β) :=
  continuous_fst.prodMk
    (((continuous_of_discreteTopology (f := fun i : Fin p ↦ altMaxValue (shiftBase β i.1))).comp
      continuous_fst).sub continuous_snd)

/-- `altConjMap β` is measurable on `Fin p × ℝ`. -/
theorem measurable_altConjMap (β : Fin p → ℝ) : Measurable (altConjMap β) :=
  (continuous_altConjMap β).measurable

lemma mapsTo_altConjMap_extGreedyAltDomain (β : Fin p → ℝ) :
    MapsTo (altConjMap β) (extGreedyAltDomain β) (lazyAltDomain β) := by
  rintro ⟨i, x⟩ hx; rw [mem_extGreedyAltDomain_iff] at hx
  rw [altConjMap_apply, mem_lazyAltDomain_iff]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

lemma mapsTo_altConjMap_lazyAltDomain (β : Fin p → ℝ) :
    MapsTo (altConjMap β) (lazyAltDomain β) (extGreedyAltDomain β) := by
  rintro ⟨i, x⟩ hx; rw [mem_lazyAltDomain_iff] at hx
  rw [altConjMap_apply, mem_extGreedyAltDomain_iff]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- `altConjMap β` is a bijection between `extGreedyAltDomain β` and `lazyAltDomain β`. -/
theorem bijOn_altConjMap_extGreedyAltDomain (β : Fin p → ℝ) :
    BijOn (altConjMap β) (extGreedyAltDomain β) (lazyAltDomain β) :=
  ⟨mapsTo_altConjMap_extGreedyAltDomain β,
    (Function.Involutive.injective (altConjMap_altConjMap β)).injOn,
    fun z hz ↦ ⟨altConjMap β z, mapsTo_altConjMap_lazyAltDomain β hz, altConjMap_altConjMap β z⟩⟩

lemma mapsTo_altConjMap_greedyAltDomain (β : Fin p → ℝ) :
    MapsTo (altConjMap β) (greedyAltDomain p) (lazyAltCoreDomain β) := by
  rintro ⟨i, x⟩ hx; rw [mem_greedyAltDomain_iff] at hx
  rw [altConjMap_apply, mem_lazyAltCoreDomain_iff]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

lemma mapsTo_altConjMap_lazyAltCoreDomain (β : Fin p → ℝ) :
    MapsTo (altConjMap β) (lazyAltCoreDomain β) (greedyAltDomain p) := by
  rintro ⟨i, x⟩ hx; rw [mem_lazyAltCoreDomain_iff] at hx
  rw [altConjMap_apply, mem_greedyAltDomain_iff]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- `altConjMap β` is a bijection between `greedyAltDomain p` and `lazyAltCoreDomain β`. -/
theorem bijOn_altConjMap_greedyAltDomain (β : Fin p → ℝ) :
    BijOn (altConjMap β) (greedyAltDomain p) (lazyAltCoreDomain β) :=
  ⟨mapsTo_altConjMap_greedyAltDomain β,
    (Function.Involutive.injective (altConjMap_altConjMap β)).injOn,
    fun z hz ↦ ⟨altConjMap β z, mapsTo_altConjMap_lazyAltCoreDomain β hz,
      altConjMap_altConjMap β z⟩⟩

/-- Measurable equivalence `extGreedyAltDomain β ≃ᵐ lazyAltDomain β` induced by `altConjMap β`. -/
noncomputable def altConjMeasurableEquiv (β : Fin p → ℝ) :
    extGreedyAltDomain β ≃ᵐ lazyAltDomain β where
  toFun z := ⟨altConjMap β z.1, mapsTo_altConjMap_extGreedyAltDomain β z.2⟩
  invFun z := ⟨altConjMap β z.1, mapsTo_altConjMap_lazyAltDomain β z.2⟩
  left_inv z := Subtype.ext (altConjMap_altConjMap β z.1)
  right_inv z := Subtype.ext (altConjMap_altConjMap β z.1)
  measurable_toFun := ((measurable_altConjMap β).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := ((measurable_altConjMap β).comp measurable_subtype_coe).subtype_mk

@[simp] lemma altConjMeasurableEquiv_apply (β : Fin p → ℝ) (z : extGreedyAltDomain β) :
    ((altConjMeasurableEquiv β z) : Fin p × ℝ) = altConjMap β z.1 := rfl
@[simp] lemma altConjMeasurableEquiv_symm_apply (β : Fin p → ℝ) (z : lazyAltDomain β) :
    (((altConjMeasurableEquiv β).symm z) : Fin p × ℝ) = altConjMap β z.1 := rfl

/-- Measurable equivalence `greedyAltDomain p ≃ᵐ lazyAltCoreDomain β` induced by
`altConjMap β`. -/
noncomputable def altConjCoreMeasurableEquiv (β : Fin p → ℝ) :
    greedyAltDomain p ≃ᵐ lazyAltCoreDomain β where
  toFun z := ⟨altConjMap β z.1, mapsTo_altConjMap_greedyAltDomain β z.2⟩
  invFun z := ⟨altConjMap β z.1, mapsTo_altConjMap_lazyAltCoreDomain β z.2⟩
  left_inv z := Subtype.ext (altConjMap_altConjMap β z.1)
  right_inv z := Subtype.ext (altConjMap_altConjMap β z.1)
  measurable_toFun := ((measurable_altConjMap β).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := ((measurable_altConjMap β).comp measurable_subtype_coe).subtype_mk

@[simp] lemma altConjCoreMeasurableEquiv_apply (β : Fin p → ℝ) (z : greedyAltDomain p) :
    ((altConjCoreMeasurableEquiv β z) : Fin p × ℝ) = altConjMap β z.1 := rfl
@[simp] lemma altConjCoreMeasurableEquiv_symm_apply (β : Fin p → ℝ) (z : lazyAltCoreDomain β) :
    (((altConjCoreMeasurableEquiv β).symm z) : Fin p × ℝ) = altConjMap β z.1 := rfl

/-- Conjugacy $\phi_{\boldsymbol{\beta}} \circ T_{\boldsymbol{\beta}} =
L_{\boldsymbol{\beta}} \circ \phi_{\boldsymbol{\beta}}$ on `extGreedyAltDomain β`. -/
theorem altConjMap_comp_extAltBetaMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × ℝ} (hz : z ∈ extGreedyAltDomain β) :
    altConjMap β (extAltBetaMap β z) = lazyAltBetaMap β (altConjMap β z) := by
  rcases z with ⟨i, x⟩; rw [mem_extGreedyAltDomain_iff] at hz; dsimp only at hz
  have hbi0 : 0 < β i := zero_lt_one.trans (hβ i)
  have hrec := cyclicBase_mul_altMaxValue_shiftBase hβ i.1
  rw [cyclicBase_fin_val, ← shiftBase_succ_fin] at hrec
  rw [extAltBetaMap_apply, altConjMap_apply, altConjMap_apply]
  by_cases h1 : x < 1
  · rw [extBetaMap_of_lt_one _ h1, betaMap_apply,
      lazyAltBetaMap_of_lt β (by dsimp only; linarith)]
    refine Prod.ext rfl ?_; dsimp only
    have hnn : 0 ≤ β i * x := mul_nonneg hbi0.le hz.1
    have hfl : (⌊β i * x⌋ : ℝ) = (Nat.floor (β i * x) : ℝ) := by
      rw [Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hnn,
        by exact_mod_cast Nat.lt_floor_add_one (β i * x)⟩, Int.cast_natCast]
    have harg : β i * (altMaxValue (shiftBase β i.1) - x) -
        altMaxValue (shiftBase β (i + 1).1) = ((Nat.ceil (β i) - 1 : ℕ) : ℝ) - β i * x := by
      linarith
    rw [harg, ceil_sub_mul_eq_sub_floor hbi0 hz.1 h1, Int.fract, hfl]
    have hfl_lt : Nat.floor (β i * x) < Nat.ceil (β i) :=
      Nat.lt_ceil.mpr ((Nat.floor_le hnn).trans_lt (mul_lt_of_lt_one_right hbi0 h1))
    have hcpos : 0 < Nat.ceil (β i) := Nat.ceil_pos.mpr hbi0
    rw [Nat.cast_sub (by omega : Nat.floor (β i * x) ≤ Nat.ceil (β i) - 1)]; linarith
  · rw [extBetaMap_of_one_le _ (not_lt.mp h1),
      lazyAltBetaMap_of_le β (by dsimp only; linarith [not_lt.mp h1])]
    refine Prod.ext rfl ?_; dsimp only; linarith

/-- Iterated conjugacy
$\phi_{\boldsymbol{\beta}} \circ T_{\boldsymbol{\beta}}^n =
L_{\boldsymbol{\beta}}^n \circ \phi_{\boldsymbol{\beta}}$ on `extGreedyAltDomain β`. -/
theorem altConjMap_comp_extAltBetaMap_iterate {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × ℝ} (hz : z ∈ extGreedyAltDomain β) (n : ℕ) :
    altConjMap β ((extAltBetaMap β)^[n] z) = (lazyAltBetaMap β)^[n] (altConjMap β z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      altConjMap_comp_extAltBetaMap hβ
        (((mapsTo_extAltBetaMap_extGreedyAltDomain hβ).iterate n) hz), ih]

/-- Conjugacy $\phi_{\boldsymbol{\beta}} \circ T_{\boldsymbol{\beta}} =
L_{\boldsymbol{\beta}} \circ \phi_{\boldsymbol{\beta}}$ on `greedyAltDomain p`. -/
theorem altConjMap_comp_altBetaMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × ℝ} (hz : z ∈ greedyAltDomain p) :
    altConjMap β (altBetaMap β z) = lazyAltBetaMap β (altConjMap β z) := by
  have hz' : z ∈ extGreedyAltDomain β := by
    rw [mem_greedyAltDomain_iff] at hz; rw [mem_extGreedyAltDomain_iff]
    exact ⟨hz.1, hz.2.trans_le (one_le_altMaxValue (shiftBase_one_lt hβ _))⟩
  rw [← extAltBetaMap_eq_altBetaMap_of_lt_one β (mem_greedyAltDomain_iff.mp hz).2]
  exact altConjMap_comp_extAltBetaMap hβ hz'

/-- Digit reflection from greedy to lazy: for $x \in [0, x_{\boldsymbol{\beta}})$, the $n$-th lazy
digit of $x_{\boldsymbol{\beta}} - x$ equals $\lceil \beta_n \rceil - 1$ minus the $n$-th greedy
digit of $x$. -/
theorem lazyAltDigit_sub_eq_ceil_sub_one_sub_greedyDigit {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ico 0 (altMaxValue β)) (n : ℕ) :
    lazyAltDigit β (altMaxValue β - x) n =
      Nat.ceil (cyclicBase β n) - 1 - greedyDigit (cyclicBase β) x n := by
  rw [lazyAltDigit_eq_ceil hβ (altMaxValue β - x) n]
  have hz0 : ((0 : Fin p), x) ∈ extGreedyAltDomain β := by simpa using hx
  have hconj0 : ((0 : Fin p), altMaxValue β - x) = altConjMap β (0, x) := by
    rw [altConjMap_apply, Fin.val_zero, shiftBase_zero]
  rw [hconj0, ← altConjMap_comp_extAltBetaMap_iterate hβ hz0 n]
  have hfst : ((extAltBetaMap β)^[n] (0, x)).1 = Fin.ofNat p n := by
    simpa using extAltBetaMap_iterate_fst β n (0, x)
  have hconj_snd : (altConjMap β ((extAltBetaMap β)^[n] (0, x))).2 =
      altMaxValue (shiftBase β n) - greedyRem (cyclicBase β) n x := by
    rw [altConjMap_def, hfst, shiftBase_ofNat_val, greedyRem_cyclicBase_eq_extAltBetaMap_snd]
  rw [hconj_snd]
  have hrec := cyclicBase_mul_altMaxValue_shiftBase hβ n
  have harg : cyclicBase β n * (altMaxValue (shiftBase β n) - greedyRem (cyclicBase β) n x) -
      altMaxValue (shiftBase β (n + 1)) =
      ((Nat.ceil (cyclicBase β n) - 1 : ℕ) : ℝ) -
        cyclicBase β n * greedyRem (cyclicBase β) n x := by linarith
  rw [harg, greedyDigit_def]
  have hbn : 0 < cyclicBase β n := cyclicBase_pos hβ n
  have hy0 : 0 ≤ greedyRem (cyclicBase β) n x := greedyRem_nonneg (cyclicBase_one_lt hβ) hx.1 n
  split_ifs with h1
  · exact ceil_sub_mul_eq_sub_floor hbn hy0 h1
  · have hy1 : 1 ≤ greedyRem (cyclicBase β) n x := not_lt.mp h1
    have hlt : ((Nat.ceil (cyclicBase β n) - 1 : ℕ) : ℝ) < cyclicBase β n :=
      Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr hbn) zero_lt_one)
    rw [Nat.sub_self]; exact Nat.ceil_eq_zero.mpr (by nlinarith)

/-- Digit reflection from lazy to greedy: for $x \in (0, x_{\boldsymbol{\beta}}]$, the $n$-th
greedy digit of $x_{\boldsymbol{\beta}} - x$ equals $\lceil \beta_n \rceil - 1$ minus the $n$-th
lazy digit of $x$. -/
theorem greedyDigit_sub_eq_ceil_sub_one_sub_lazyAltDigit {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue β)) (n : ℕ) :
    greedyDigit (cyclicBase β) (altMaxValue β - x) n =
      Nat.ceil (cyclicBase β n) - 1 - lazyAltDigit β x n := by
  have hy : altMaxValue β - x ∈ Ico 0 (altMaxValue β) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := lazyAltDigit_sub_eq_ceil_sub_one_sub_greedyDigit hβ hy n
  rw [sub_sub_cancel] at h
  have hlt := greedyDigit_lt_ceil (cyclicBase_one_lt hβ) hy.1 n
  have hcpos : 0 < Nat.ceil (cyclicBase β n) := Nat.ceil_pos.mpr (cyclicBase_pos hβ n)
  omega
end GreedyLazyConjugacy

section PrefixDistanceAndShift
open Filter Set Topology

/-- The left shift operator $\sigma(a_0 a_1 a_2 \cdots) = a_1 a_2 a_3 \cdots$ on `ℕ → A`. -/
def wordShift {A : Type*} (w : ℕ → A) : ℕ → A := fun n ↦ w (n + 1)

lemma wordShift_def {A : Type*} (w : ℕ → A) : wordShift w = fun n ↦ w (n + 1) := rfl
@[simp, grind =] lemma wordShift_apply {A : Type*} (w : ℕ → A) (n : ℕ) :
    wordShift w n = w (n + 1) := rfl
lemma wordShift_iterate_apply {A : Type*} (w : ℕ → A) (m n : ℕ) :
    (wordShift^[m] w) n = w (m + n) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', wordShift_apply, ih]; congr 1; omega

/-- `wordShift` is continuous for the product topology on `ℕ → A`. -/
theorem continuous_wordShift {A : Type*} [TopologicalSpace A] :
    Continuous (wordShift (A := A)) :=
  continuous_pi fun n ↦ continuous_apply (n + 1)

/-- `wordShift` is measurable for the product $\sigma$-algebra on `ℕ → A`. -/
theorem measurable_wordShift {A : Type*} [MeasurableSpace A] :
    Measurable (wordShift (A := A)) :=
  measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)

/-- The cylinder set $C_A(a_0, \ldots, a_{\ell-1}) = \{w \in A^{\mathbb{N}} \mid \forall k < \ell,
w_k = a_k\}$. -/
def prefixCylinder {A : Type*} (l : ℕ) (a : Fin l → A) : Set (ℕ → A) :=
  {w | ∀ k : Fin l, w k.1 = a k}

lemma prefixCylinder_def {A : Type*} (l : ℕ) (a : Fin l → A) :
    prefixCylinder l a = {w | ∀ k : Fin l, w k.1 = a k} := rfl
@[simp, grind =] lemma mem_prefixCylinder_iff {A : Type*} {l : ℕ} {a : Fin l → A} {w : ℕ → A} :
    w ∈ prefixCylinder l a ↔ ∀ k : Fin l, w k.1 = a k := .rfl

lemma isOpen_prefixCylinder {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (l : ℕ) (a : Fin l → A) : IsOpen (prefixCylinder l a) := by
  have heq : prefixCylinder l a = ⋂ k : Fin l, (fun w : ℕ → A ↦ w k.1) ⁻¹' {a k} := by
    ext w; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦ (isOpen_discrete _).preimage (continuous_apply k.1)

lemma measurableSet_prefixCylinder {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (l : ℕ) (a : Fin l → A) : MeasurableSet (prefixCylinder l a) := by
  have heq : prefixCylinder l a = ⋂ k : Fin l, (fun w : ℕ → A ↦ w k.1) ⁻¹' {a k} := by
    ext w; simp
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    (measurableSet_singleton (a k)).preimage (measurable_pi_apply _)

/-- The prefix distance $d(u, v) = 2^{-\min\{n \mid u_n \ne v_n\}}$ (with $d(u, u) = 0$) on
infinite words `ℕ → A`. -/
noncomputable def prefixDist {A : Type*} (u v : ℕ → A) : ℝ := by
  classical exact if h : ∃ n, u n ≠ v n then (2 : ℝ)⁻¹ ^ (Nat.find h) else 0

lemma prefixDist_def {A : Type*} (u v : ℕ → A) :
    prefixDist u v =
      (by classical exact if h : ∃ n, u n ≠ v n then (2 : ℝ)⁻¹ ^ (Nat.find h) else 0) := rfl
@[simp, grind =] lemma prefixDist_self {A : Type*} (u : ℕ → A) : prefixDist u u = 0 := by
  classical simp [prefixDist]
lemma prefixDist_nonneg {A : Type*} (u v : ℕ → A) : 0 ≤ prefixDist u v := by
  classical simp only [prefixDist]; split_ifs <;> positivity

lemma prefixDist_eq_zero_iff {A : Type*} {u v : ℕ → A} : prefixDist u v = 0 ↔ u = v := by
  classical
  simp only [prefixDist]
  constructor
  · intro h0
    by_cases hne : ∃ n, u n ≠ v n
    · simp only [hne, ↓reduceDIte] at h0
      exact absurd h0 (pow_ne_zero _ (inv_ne_zero two_ne_zero))
    · push Not at hne; exact funext hne
  · rintro rfl; simp

lemma prefixDist_symm {A : Type*} (u v : ℕ → A) : prefixDist u v = prefixDist v u := by
  classical
  simp only [prefixDist]
  by_cases h : ∃ n, u n ≠ v n
  · have h' : ∃ n, v n ≠ u n := h.imp fun _ hn ↦ hn.symm
    simp only [h, h', ↓reduceDIte]; congr 1
    exact le_antisymm (Nat.find_min' h (Nat.find_spec h').symm)
      (Nat.find_min' h' (Nat.find_spec h).symm)
  · have h' : ¬ ∃ n, v n ≠ u n := fun ⟨n, hn⟩ ↦ h ⟨n, hn.symm⟩
    simp only [h, h', ↓reduceDIte]

lemma prefixDist_le_inv_two_pow_iff {A : Type*} {u v : ℕ → A} {N : ℕ} :
    prefixDist u v ≤ (2 : ℝ)⁻¹ ^ N ↔ ∀ k < N, u k = v k := by
  classical
  simp only [prefixDist]
  by_cases h : ∃ n, u n ≠ v n
  · simp only [h, ↓reduceDIte]
    rw [pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num), Nat.le_find_iff]
    simp only [not_ne_iff]
  · simp only [h, ↓reduceDIte]; push Not at h; exact ⟨fun _ k _ ↦ h k, fun _ ↦ by positivity⟩

lemma prefixDist_lt_inv_two_pow_iff {A : Type*} {u v : ℕ → A} {N : ℕ} :
    prefixDist u v < (2 : ℝ)⁻¹ ^ N ↔ ∀ k ≤ N, u k = v k := by
  classical
  simp only [prefixDist]
  by_cases h : ∃ n, u n ≠ v n
  · simp only [h, ↓reduceDIte]
    rw [pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num), Nat.lt_find_iff]
    simp only [not_ne_iff]
  · simp only [h, ↓reduceDIte]; push Not at h; exact ⟨fun _ k _ ↦ h k, fun _ ↦ by positivity⟩

/-- For any discrete alphabet `A`, closure in the canonical product topology on `ℕ → A` coincides
with prefix-distance closure. -/
theorem mem_closure_iff_prefixDist {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {S : Set (ℕ → A)} {w : ℕ → A} :
    w ∈ closure S ↔ ∀ ε > 0, ∃ u ∈ S, prefixDist u w < ε := by
  have hprefix : w ∈ closure S ↔ ∀ N : ℕ, ∃ u ∈ S, ∀ k < N, u k = w k := by
    rw [mem_closure_iff]
    constructor
    · intro h N
      obtain ⟨u, huC, huS⟩ := h (prefixCylinder N (fun k : Fin N ↦ w k.1))
        (isOpen_prefixCylinder N _) (fun _ ↦ rfl)
      exact ⟨u, huS, fun k hk ↦ huC ⟨k, hk⟩⟩
    · intro h o ho hwo
      rw [isOpen_pi_iff] at ho; obtain ⟨I, U, hU, hIU⟩ := ho w hwo
      obtain ⟨u, huS, hu_eq⟩ := h (I.sup id + 1)
      refine ⟨u, hIU fun k hk ↦ ?_, huS⟩
      rw [hu_eq k (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))]; exact (hU k hk).2
  rw [hprefix]
  constructor
  · intro h ε hε
    have htend : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    obtain ⟨u, huS, hu_eq⟩ := h N
    exact ⟨u, huS, (prefixDist_le_inv_two_pow_iff.mpr hu_eq).trans_lt hN⟩
  · intro h N
    obtain ⟨u, huS, hlt⟩ := h ((2 : ℝ)⁻¹ ^ N) (by positivity)
    exact ⟨u, huS, prefixDist_le_inv_two_pow_iff.mp hlt.le⟩

/-- For any countable alphabet `A` with measurable singletons, the $\sigma$-algebra generated by
all prefix cylinders equals the canonical product $\sigma$-algebra on `ℕ → A`. -/
theorem generateFrom_prefixCylinder_eq_pi {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] :
    MeasurableSpace.generateFrom
      {C : Set (ℕ → A) | ∃ (l : ℕ) (a : Fin l → A), C = prefixCylinder l a} =
      (inferInstance : MeasurableSpace (ℕ → A)) := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro C ⟨l, a, rfl⟩; exact measurableSet_prefixCylinder l a
  · refine iSup_le fun n ↦ ?_
    rintro _ ⟨s, _, rfl⟩
    have heq : (fun w : ℕ → A ↦ w n) ⁻¹' s =
        ⋃ a : {f : Fin (n + 1) → A // f ⟨n, Nat.lt_succ_self n⟩ ∈ s},
          prefixCylinder (n + 1) a.1 := by
      ext w; simp only [mem_preimage, mem_iUnion, mem_prefixCylinder_iff]
      exact ⟨fun hwn ↦ ⟨⟨fun k ↦ w k.1, hwn⟩, fun _ ↦ rfl⟩,
        fun ⟨⟨f, hf⟩, hwf⟩ ↦ by simpa [hwf ⟨n, Nat.lt_succ_self n⟩] using hf⟩
    rw [heq]
    exact MeasurableSet.iUnion fun a ↦
      MeasurableSpace.measurableSet_generateFrom ⟨n + 1, a.1, rfl⟩
end PrefixDistanceAndShift

section AlternateBetaShift
open Filter Set Topology
variable {p : ℕ} [NeZero p]

/-- Maximum ceiling $\max_{i \in \{0, \ldots, p - 1\}} \lceil \beta_i \rceil$, giving the uniform
digit alphabet `Fin (maxCeil β)` for an alternate base `β`. -/
noncomputable def maxCeil (β : Fin p → ℝ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Nat.ceil (β i))

lemma maxCeil_def (β : Fin p → ℝ) :
    maxCeil β = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Nat.ceil (β i)) := rfl
lemma ceil_le_maxCeil (β : Fin p → ℝ) (i : Fin p) : Nat.ceil (β i) ≤ maxCeil β :=
  Finset.le_sup' (f := fun i ↦ Nat.ceil (β i)) (Finset.mem_univ i)
lemma ceil_cyclicBase_le_maxCeil (β : Fin p → ℝ) (n : ℕ) :
    Nat.ceil (cyclicBase β n) ≤ maxCeil β := by rw [cyclicBase_def]; exact ceil_le_maxCeil β _
lemma maxCeil_pos {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) : 0 < maxCeil β :=
  (Nat.ceil_pos.mpr (zero_lt_one.trans (hβ 0))).trans_le (ceil_le_maxCeil β 0)

/-- Cyclic shifts of an alternate base preserve `maxCeil`. -/
theorem maxCeil_shiftBase (β : Fin p → ℝ) (n : ℕ) : maxCeil (shiftBase β n) = maxCeil β := by
  refine le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ by rw [shiftBase_apply]; exact ceil_cyclicBase_le_maxCeil β _)
    (Finset.sup'_le _ _ fun j _ ↦ ?_)
  let i : Fin p := j - Fin.ofNat p n
  have hi : shiftBase β n i = β j := by
    rw [shiftBase_apply, cyclicBase_def]; congr 1; refine Fin.ext ?_
    have hsub : (Fin.ofNat p n + i).1 = j.1 := by simp [i]
    simpa [Fin.val_add, Nat.add_mod_mod] using hsub
  rw [← hi]; exact ceil_le_maxCeil (shiftBase β n) i

private lemma greedyRem_succ_eq_shift (γ : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    greedyRem γ (n + 1) x = greedyRem (fun k ↦ γ (k + 1)) n (extBetaMap (γ 0) x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [greedyRem_succ, ih]; rfl

private lemma greedyDigit_succ_eq_shift (γ : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    greedyDigit γ x (n + 1) = greedyDigit (fun k ↦ γ (k + 1)) (extBetaMap (γ 0) x) n := by
  rw [greedyDigit_def, greedyDigit_def, greedyRem_succ_eq_shift]

private lemma measurable_extBetaMap (b : ℝ) : Measurable (extBetaMap b) := by
  have hfun : extBetaMap b =
      fun x : ℝ ↦ if x < 1 then betaMap b x else b * x - ((Nat.ceil b - 1 : ℕ) : ℝ) :=
    funext fun x ↦ extBetaMap_def b x
  rw [hfun]; exact Measurable.ite measurableSet_Iio (measurable_betaMap b) (by fun_prop)

private lemma measurable_greedyRem (γ : ℕ → ℝ) (n : ℕ) :
    Measurable (fun x : ℝ ↦ greedyRem γ n x) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact (measurable_extBetaMap (γ n)).comp ih

private lemma measurable_greedyDigit (γ : ℕ → ℝ) (n : ℕ) :
    Measurable (fun x : ℝ ↦ greedyDigit γ x n) := by
  have hfun : (fun x : ℝ ↦ greedyDigit γ x n) =
      fun x ↦ if greedyRem γ n x < 1 then Nat.floor (γ n * greedyRem γ n x)
        else Nat.ceil (γ n) - 1 := funext fun x ↦ greedyDigit_def γ x n
  rw [hfun]
  exact Measurable.ite (measurableSet_Iio.preimage (measurable_greedyRem γ n))
    (Nat.measurable_floor.comp (measurable_const.mul (measurable_greedyRem γ n))) measurable_const

/-- The greedy $\boldsymbol{\beta}^{(i)}$-expansion word $d_{\boldsymbol{\beta}^{(i)}}(x)$ in
`ℕ → Fin (maxCeil β)`. -/
noncomputable def greedyAltWordShift (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) (x : ℝ) :
    ℕ → Fin (maxCeil β) :=
  fun n ↦
    if h : greedyDigit (cyclicBase (shiftBase β i)) x n < maxCeil β then
      ⟨greedyDigit (cyclicBase (shiftBase β i)) x n, h⟩
    else ⟨0, maxCeil_pos hβ⟩

lemma greedyAltWordShift_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) (x : ℝ) (n : ℕ) :
    greedyAltWordShift β hβ i x n =
      if h : greedyDigit (cyclicBase (shiftBase β i)) x n < maxCeil β then
        ⟨greedyDigit (cyclicBase (shiftBase β i)) x n, h⟩
      else ⟨0, maxCeil_pos hβ⟩ := rfl

lemma greedyAltWordShift_val {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (i : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (n : ℕ) :
    (greedyAltWordShift β hβ i x n).1 = greedyDigit (cyclicBase (shiftBase β i)) x n := by
  have hlt : greedyDigit (cyclicBase (shiftBase β i)) x n < maxCeil β :=
    (greedyDigit_lt_ceil (cyclicBase_one_lt (shiftBase_one_lt hβ i)) hx n).trans_le
      (by rw [← maxCeil_shiftBase β i]; exact ceil_cyclicBase_le_maxCeil (shiftBase β i) n)
  simp only [greedyAltWordShift_def, hlt, ↓reduceDIte]

lemma greedyAltWordShift_mod (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) (x : ℝ) :
    greedyAltWordShift β hβ (i % p) x = greedyAltWordShift β hβ i x := by
  ext n; simp only [greedyAltWordShift_def, shiftBase_mod]

lemma wordShift_greedyAltWordShift {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (i : ℕ)
    {x : ℝ} (hx : x ∈ Ico 0 1) :
    wordShift (greedyAltWordShift β hβ i x) =
      greedyAltWordShift β hβ (i + 1) (betaMap (cyclicBase β i) x) := by
  ext n
  rw [wordShift_apply, greedyAltWordShift_val hβ i hx.1 (n + 1),
    greedyAltWordShift_val hβ (i + 1) (betaMap_mem_Ico _ _).1 n, greedyDigit_succ_eq_shift]
  have h0 : cyclicBase (shiftBase β i) 0 = cyclicBase β i := by simp
  have hshift : (fun k ↦ cyclicBase (shiftBase β i) (k + 1)) =
      cyclicBase (shiftBase β (i + 1)) := by
    ext k; simp only [cyclicBase_shiftBase]; congr 1; omega
  rw [h0, hshift, extBetaMap_of_lt_one _ hx.2]

/-- The set $D_{\boldsymbol{\beta}^{(i)}}$ of greedy $\boldsymbol{\beta}^{(i)}$-expansions of
numbers in $[0, 1)$. -/
noncomputable def greedyAltExpSetShift (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) :
    Set (ℕ → Fin (maxCeil β)) :=
  greedyAltWordShift β hβ i '' Ico 0 1

lemma greedyAltExpSetShift_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) :
    greedyAltExpSetShift β hβ i = greedyAltWordShift β hβ i '' Ico 0 1 := rfl
lemma greedyAltExpSetShift_mod (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) :
    greedyAltExpSetShift β hβ (i % p) = greedyAltExpSetShift β hβ i := by
  simp only [greedyAltExpSetShift_def, greedyAltWordShift_mod]

/-- The $\boldsymbol{\beta}^{(i)}$-shift $S_{\boldsymbol{\beta}^{(i)}} =
\overline{D_{\boldsymbol{\beta}^{(i)}}}$. -/
noncomputable def altShiftSetShift (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) :
    Set (ℕ → Fin (maxCeil β)) :=
  closure (greedyAltExpSetShift β hβ i)

lemma altShiftSetShift_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) :
    altShiftSetShift β hβ i = closure (greedyAltExpSetShift β hβ i) := rfl
lemma altShiftSetShift_mod (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) :
    altShiftSetShift β hβ (i % p) = altShiftSetShift β hβ i := by
  simp only [altShiftSetShift_def, greedyAltExpSetShift_mod]

/-- Shift invariance across cyclic shifts: if $w \in S_{\boldsymbol{\beta}^{(n)}}$ then
$\sigma(w) \in S_{\boldsymbol{\beta}^{(n+1)}}$. -/
theorem wordShift_mem_altShiftSetShift_succ {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (n : ℕ)
    {w : ℕ → Fin (maxCeil β)} (hw : w ∈ altShiftSetShift β hβ n) :
    wordShift w ∈ altShiftSetShift β hβ (n + 1) := by
  have hmaps : wordShift '' greedyAltExpSetShift β hβ n ⊆ greedyAltExpSetShift β hβ (n + 1) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨betaMap (cyclicBase β n) x, betaMap_mem_Ico _ _,
      (wordShift_greedyAltWordShift hβ n hx).symm⟩
  exact closure_mono hmaps
    (image_closure_subset_closure_image (continuous_wordShift (A := Fin (maxCeil β))) ⟨w, hw, rfl⟩)

/-- The alternate-base $\boldsymbol{\beta}$-shift domain
$\bigcup_{i=0}^{p-1} (\{i\} \times S_{\boldsymbol{\beta}^{(i)}})$. -/
noncomputable def altShiftDomain (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Set (Fin p × (ℕ → Fin (maxCeil β))) :=
  {z | z.2 ∈ altShiftSetShift β hβ z.1.1}

lemma altShiftDomain_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    altShiftDomain β hβ = {z | z.2 ∈ altShiftSetShift β hβ z.1.1} := rfl
@[simp, grind =] lemma mem_altShiftDomain_iff {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × (ℕ → Fin (maxCeil β))} :
    z ∈ altShiftDomain β hβ ↔ z.2 ∈ altShiftSetShift β hβ z.1.1 := .rfl

/-- `altShiftDomain β hβ` is closed in `Fin p × (ℕ → Fin (maxCeil β))`. -/
theorem isClosed_altShiftDomain (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    IsClosed (altShiftDomain β hβ) := by
  have heq : altShiftDomain β hβ =
      ⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ altShiftSetShift β hβ i.1 := by ext ⟨i, w⟩; simp
  rw [heq]; exact isClosed_iUnion_of_finite fun i ↦ (isClosed_discrete _).prod isClosed_closure

/-- `altShiftDomain β hβ` is measurable in `Fin p × (ℕ → Fin (maxCeil β))`. -/
theorem measurableSet_altShiftDomain (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    MeasurableSet (altShiftDomain β hβ) :=
  (isClosed_altShiftDomain β hβ).measurableSet

/-- The skew-product shift map $\sigma_p(i, w) = (i + 1, \sigma(w))$ on `Fin p × (ℕ → A)`. -/
def altShiftMap {A : Type*} (z : Fin p × (ℕ → A)) : Fin p × (ℕ → A) := (z.1 + 1, wordShift z.2)

lemma altShiftMap_def {A : Type*} (z : Fin p × (ℕ → A)) :
    altShiftMap z = (z.1 + 1, wordShift z.2) := rfl
@[simp, grind =] lemma altShiftMap_apply {A : Type*} (i : Fin p) (w : ℕ → A) :
    altShiftMap (i, w) = (i + 1, wordShift w) := rfl

/-- `altShiftMap` is continuous on `Fin p × (ℕ → A)`. -/
theorem continuous_altShiftMap {A : Type*} [TopologicalSpace A] :
    Continuous (altShiftMap (p := p) (A := A)) :=
  ((continuous_of_discreteTopology (f := fun i : Fin p ↦ i + 1)).comp continuous_fst).prodMk
    (continuous_wordShift.comp continuous_snd)

/-- `altShiftMap` is measurable on `Fin p × (ℕ → A)`. -/
theorem measurable_altShiftMap {A : Type*} [MeasurableSpace A] :
    Measurable (altShiftMap (p := p) (A := A)) :=
  ((measurable_of_countable (fun i : Fin p ↦ i + 1)).comp measurable_fst).prodMk
    (measurable_wordShift.comp measurable_snd)

/-- `altShiftMap` maps `altShiftDomain β hβ` into itself. -/
theorem mapsTo_altShiftMap_altShiftDomain {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    MapsTo (altShiftMap (p := p)) (altShiftDomain β hβ) (altShiftDomain β hβ) := by
  rintro ⟨i, w⟩ hw; rw [mem_altShiftDomain_iff] at hw
  rw [altShiftMap_apply, mem_altShiftDomain_iff]; dsimp only at hw ⊢
  rw [show altShiftSetShift β hβ (i + 1).1 = altShiftSetShift β hβ (i.1 + 1) by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, altShiftSetShift_mod]]
  exact wordShift_mem_altShiftSetShift_succ hβ i.1 hw

/-- The coding map $\psi_{\boldsymbol{\beta}}(i, x) = (i, d_{\boldsymbol{\beta}^{(i)}}(x))$. -/
noncomputable def altCodingMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : Fin p × ℝ) :
    Fin p × (ℕ → Fin (maxCeil β)) :=
  (z.1, greedyAltWordShift β hβ z.1.1 z.2)

lemma altCodingMap_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : Fin p × ℝ) :
    altCodingMap β hβ z = (z.1, greedyAltWordShift β hβ z.1.1 z.2) := rfl
@[simp, grind =] lemma altCodingMap_apply (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (i : Fin p) (x : ℝ) :
    altCodingMap β hβ (i, x) = (i, greedyAltWordShift β hβ i.1 x) := rfl

/-- `altCodingMap β hβ` maps `greedyAltDomain p` into `altShiftDomain β hβ`. -/
theorem mapsTo_altCodingMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    MapsTo (altCodingMap β hβ) (greedyAltDomain p) (altShiftDomain β hβ) := by
  rintro ⟨i, x⟩ hx; rw [mem_greedyAltDomain_iff] at hx
  rw [altCodingMap_apply, mem_altShiftDomain_iff]; exact subset_closure ⟨x, hx, rfl⟩

/-- `altCodingMap β hβ` is measurable on `Fin p × ℝ`. -/
theorem measurable_altCodingMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measurable (altCodingMap β hβ) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun n ↦ ?_)
  refine measurable_of_fin_prod _ fun i ↦ ?_; dsimp only
  let f : ℕ → Fin (maxCeil β) := fun d ↦ if h : d < maxCeil β then ⟨d, h⟩ else ⟨0, maxCeil_pos hβ⟩
  have heq : (fun x : ℝ ↦ greedyAltWordShift β hβ i.1 x n) =
      fun x ↦ f (greedyDigit (cyclicBase (shiftBase β i.1)) x n) := by
    ext x; simp [greedyAltWordShift_def, f]
  rw [heq]; exact (measurable_of_countable f).comp (measurable_greedyDigit _ n)

/-- Semi-conjugacy $\psi_{\boldsymbol{\beta}} \circ T_{\boldsymbol{\beta}} =
\sigma_p \circ \psi_{\boldsymbol{\beta}}$ on `greedyAltDomain p`. -/
theorem altCodingMap_comp_altBetaMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    {z : Fin p × ℝ} (hz : z ∈ greedyAltDomain p) :
    altCodingMap β hβ (altBetaMap β z) = altShiftMap (altCodingMap β hβ z) := by
  rcases z with ⟨i, x⟩; rw [mem_greedyAltDomain_iff] at hz
  rw [altBetaMap_apply, altCodingMap_apply, altCodingMap_apply, altShiftMap_apply]
  refine Prod.ext rfl ?_
  rw [show greedyAltWordShift β hβ (i + 1).1 (betaMap (β i) x) =
      greedyAltWordShift β hβ (i.1 + 1) (betaMap (cyclicBase β i.1) x) by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, greedyAltWordShift_mod, cyclicBase_fin_val],
    wordShift_greedyAltWordShift hβ i.1 hz]

/-- The decoding map $\pi_{\boldsymbol{\beta}}(i, w) =
(i, \sum_{n=0}^{\infty} w_n / \prod_{k=0}^n \beta_{i+k})$, a continuous left-inverse to
`altCodingMap β hβ`. -/
noncomputable def altDecodeMap (β : Fin p → ℝ) (z : Fin p × (ℕ → Fin (maxCeil β))) : Fin p × ℝ :=
  (z.1, ∑' n : ℕ, ((z.2 n).1 : ℝ) / baseWeight (cyclicBase (shiftBase β z.1.1)) n)

lemma altDecodeMap_def (β : Fin p → ℝ) (z : Fin p × (ℕ → Fin (maxCeil β))) :
    altDecodeMap β z =
      (z.1, ∑' n : ℕ, ((z.2 n).1 : ℝ) / baseWeight (cyclicBase (shiftBase β z.1.1)) n) := rfl
@[simp, grind =] lemma altDecodeMap_apply (β : Fin p → ℝ)
    (i : Fin p) (w : ℕ → Fin (maxCeil β)) :
    altDecodeMap β (i, w) =
      (i, ∑' n : ℕ, ((w n).1 : ℝ) / baseWeight (cyclicBase (shiftBase β i.1)) n) := rfl

private lemma summable_maxCeil_div_baseWeight {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (i : ℕ) :
    Summable fun n : ℕ ↦ (maxCeil β : ℝ) / baseWeight (cyclicBase (shiftBase β i)) n := by
  have hs := (summable_altMaxValue (shiftBase_one_lt hβ i)).mul_left (maxCeil β : ℝ)
  refine .of_nonneg_of_le
    (fun n ↦ div_nonneg (Nat.cast_nonneg _)
      (baseWeight_pos (cyclicBase_pos (shiftBase_one_lt hβ i)) n).le) (fun n ↦ ?_) hs
  have h1 : (1 : ℝ) ≤ ((Nat.ceil (cyclicBase (shiftBase β i) n) - 1 : ℕ) : ℝ) := by
    have h2 : 2 ≤ Nat.ceil (cyclicBase (shiftBase β i) n) :=
      Nat.add_one_le_iff.mpr
        (Nat.lt_ceil.mpr (by exact_mod_cast cyclicBase_one_lt (shiftBase_one_lt hβ i) n))
    exact_mod_cast (show 1 ≤ Nat.ceil (cyclicBase (shiftBase β i) n) - 1 by omega)
  have hbw := baseWeight_pos (cyclicBase_pos (shiftBase_one_lt hβ i)) n
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (maxCeil β)]) hbw.le

/-- `altDecodeMap β` is continuous on `Fin p × (ℕ → Fin (maxCeil β))`. -/
theorem continuous_altDecodeMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    Continuous (altDecodeMap β) := by
  refine continuous_fst.prodMk (continuous_of_fin_prod _ fun i ↦ ?_); dsimp only
  refine continuous_tsum
    (fun n ↦ ((continuous_of_discreteTopology
      (f := fun d : Fin (maxCeil β) ↦ (d.1 : ℝ))).comp (continuous_apply n)).div_const _)
    (summable_maxCeil_div_baseWeight hβ i.1) fun n w ↦ ?_
  have hbw := baseWeight_pos (cyclicBase_pos (shiftBase_one_lt hβ i.1)) n
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hbw.le)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (w n).2.le) hbw.le

/-- `altDecodeMap β` is measurable on `Fin p × (ℕ → Fin (maxCeil β))`. -/
theorem measurable_altDecodeMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    Measurable (altDecodeMap β) :=
  (continuous_altDecodeMap hβ).measurable

/-- `altDecodeMap β` is a left-inverse to `altCodingMap β hβ` on `extGreedyAltDomain β`. -/
theorem altDecodeMap_comp_altCodingMap_ext {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × ℝ} (hz : z ∈ extGreedyAltDomain β) :
    altDecodeMap β (altCodingMap β hβ z) = z := by
  rcases z with ⟨i, x⟩; rw [mem_extGreedyAltDomain_iff] at hz
  rw [altCodingMap_apply, altDecodeMap_apply]; refine Prod.ext rfl ?_
  have hrep := isBaseRepresentation_greedyDigit_cyclicBase (shiftBase_one_lt hβ i.1) hz
  rw [isBaseRepresentation_iff] at hrep
  have hfun : (fun n : ℕ ↦ ((greedyAltWordShift β hβ i.1 x n).1 : ℝ) /
      baseWeight (cyclicBase (shiftBase β i.1)) n) =
      fun n ↦ (greedyDigit (cyclicBase (shiftBase β i.1)) x n : ℝ) /
        baseWeight (cyclicBase (shiftBase β i.1)) n := by
    ext n; rw [greedyAltWordShift_val hβ i.1 hz.1 n]
  rw [hfun]; exact hrep.tsum_eq

/-- `altDecodeMap β` is a left-inverse to `altCodingMap β hβ` on `greedyAltDomain p`. -/
theorem altDecodeMap_comp_altCodingMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × ℝ} (hz : z ∈ greedyAltDomain p) :
    altDecodeMap β (altCodingMap β hβ z) = z := by
  refine altDecodeMap_comp_altCodingMap_ext hβ ?_
  rw [mem_greedyAltDomain_iff] at hz; rw [mem_extGreedyAltDomain_iff]
  exact ⟨hz.1, hz.2.trans_le (one_le_altMaxValue (shiftBase_one_lt hβ _))⟩

/-- `altCodingMap β hβ` is injective on `greedyAltDomain p`. -/
theorem injOn_altCodingMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    InjOn (altCodingMap β hβ) (greedyAltDomain p) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
  have := congrArg (altDecodeMap β) heq
  rwa [altDecodeMap_comp_altCodingMap hβ hz₁, altDecodeMap_comp_altCodingMap hβ hz₂] at this

/-- For every alternate base `β`, the coding map `altCodingMap β hβ` is not surjective from
`greedyAltDomain p` onto `altShiftDomain β hβ`. -/
theorem not_surjOn_altCodingMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    ¬ SurjOn (altCodingMap β hβ) (greedyAltDomain p) (altShiftDomain β hβ) := by
  intro hsurj
  let x : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hx_mem : ∀ k : ℕ, x k ∈ Ico (0 : ℝ) 1 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hle : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact ⟨by linarith, by linarith⟩
  let wseq : ℕ → (ℕ → Fin (maxCeil β)) := fun k ↦ greedyAltWordShift β hβ 0 (x k)
  have hwseq_mem : ∀ k : ℕ, wseq k ∈ altShiftSetShift β hβ 0 := fun k ↦
    subset_closure ⟨x k, hx_mem k, rfl⟩
  obtain ⟨w, hw_mem, φ, hφ_mono, hφ_lim⟩ := isClosed_closure.isCompact.tendsto_subseq hwseq_mem
  have hzw : ((0 : Fin p), w) ∈ altShiftDomain β hβ := by
    rw [mem_altShiftDomain_iff, Fin.val_zero]; exact hw_mem
  have hdec_lim : Tendsto (fun n ↦ altDecodeMap β (0, wseq (φ n))) atTop
      (nhds (altDecodeMap β (0, w))) :=
    (continuous_altDecodeMap hβ).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hφ_lim)
  have hdec_eq : (fun n ↦ altDecodeMap β (0, wseq (φ n))) = fun n ↦ ((0 : Fin p), x (φ n)) := by
    ext n
    · simp [altDecodeMap_apply]
    · exact congrArg Prod.snd (altDecodeMap_comp_altCodingMap hβ
        (mem_greedyAltDomain_iff.mpr (hx_mem (φ n)) : ((0 : Fin p), x (φ n)) ∈ greedyAltDomain p))
  have hx_lim : Tendsto x atTop (nhds 1) := by
    have hcomp_eq : (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) =
        (fun r : ℝ ↦ r⁻¹) ∘ fun k : ℕ ↦ (k : ℝ) + 2 := by ext k; simp [one_div]
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (nhds 0) := by
      rw [hcomp_eq]
      exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa [x] using tendsto_const_nhds.sub hinv
  rw [hdec_eq] at hdec_lim
  have hdec_w : altDecodeMap β (0, w) = (0, 1) :=
    tendsto_nhds_unique hdec_lim
      (tendsto_const_nhds.prodMk_nhds (hx_lim.comp hφ_mono.tendsto_atTop))
  obtain ⟨z, hz_mem, hz_eq⟩ := hsurj hzw
  have hz_val : z = (0, 1) := by rw [← altDecodeMap_comp_altCodingMap hβ hz_mem, hz_eq, hdec_w]
  rw [hz_val, mem_greedyAltDomain_iff] at hz_mem; exact lt_irrefl (1 : ℝ) hz_mem.2
end AlternateBetaShift

section LazyBetaShiftAndReflection
open Filter Set Topology
variable {p : ℕ} [NeZero p]

/-- The lazy $\boldsymbol{\beta}^{(i)}$-expansion word $\ell_{\boldsymbol{\beta}^{(i)}}(x)$ in
`ℕ → Fin (maxCeil β)`. -/
noncomputable def lazyAltWordShift (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) (x : ℝ) :
    ℕ → Fin (maxCeil β) :=
  fun n ↦
    if h : lazyAltDigit (shiftBase β i) x n < maxCeil β then
      ⟨lazyAltDigit (shiftBase β i) x n, h⟩
    else ⟨0, maxCeil_pos hβ⟩

lemma lazyAltWordShift_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) (x : ℝ) (n : ℕ) :
    lazyAltWordShift β hβ i x n =
      if h : lazyAltDigit (shiftBase β i) x n < maxCeil β then
        ⟨lazyAltDigit (shiftBase β i) x n, h⟩
      else ⟨0, maxCeil_pos hβ⟩ := rfl

lemma lazyAltWordShift_val {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (i : ℕ)
    {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue (shiftBase β i))) (n : ℕ) :
    (lazyAltWordShift β hβ i x n).1 = lazyAltDigit (shiftBase β i) x n := by
  have hlt : lazyAltDigit (shiftBase β i) x n < maxCeil β :=
    (lazyAltDigit_lt_ceil (shiftBase_one_lt hβ i) hx n).trans_le
      (by rw [← maxCeil_shiftBase β i]; exact ceil_cyclicBase_le_maxCeil (shiftBase β i) n)
  simp only [lazyAltWordShift_def, hlt, ↓reduceDIte]

lemma lazyAltWordShift_mod (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) (x : ℝ) :
    lazyAltWordShift β hβ (i % p) x = lazyAltWordShift β hβ i x := by
  ext n; simp only [lazyAltWordShift_def, shiftBase_mod]

/-- The set $D_{\boldsymbol{\beta}^{(i)}}'$ of lazy $\boldsymbol{\beta}^{(i)}$-expansions of
numbers in $(x_{\boldsymbol{\beta}^{(i)}} - 1, x_{\boldsymbol{\beta}^{(i)}}]$. -/
noncomputable def lazyAltExpSetShift (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) :
    Set (ℕ → Fin (maxCeil β)) :=
  lazyAltWordShift β hβ i '' Ioc (altMaxValue (shiftBase β i) - 1) (altMaxValue (shiftBase β i))

lemma lazyAltExpSetShift_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) :
    lazyAltExpSetShift β hβ i =
      lazyAltWordShift β hβ i ''
        Ioc (altMaxValue (shiftBase β i) - 1) (altMaxValue (shiftBase β i)) := rfl

/-- The lazy $\boldsymbol{\beta}^{(i)}$-shift $S_{\boldsymbol{\beta}^{(i)}}' =
\overline{D_{\boldsymbol{\beta}^{(i)}}'}$. -/
noncomputable def lazyAltShiftSetShift (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) :
    Set (ℕ → Fin (maxCeil β)) :=
  closure (lazyAltExpSetShift β hβ i)

lemma lazyAltShiftSetShift_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : ℕ) :
    lazyAltShiftSetShift β hβ i = closure (lazyAltExpSetShift β hβ i) := rfl

/-- The lazy alternate-base $\boldsymbol{\beta}$-shift domain
$\bigcup_{i=0}^{p-1} (\{i\} \times S_{\boldsymbol{\beta}^{(i)}}')$. -/
noncomputable def lazyAltShiftDomain (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Set (Fin p × (ℕ → Fin (maxCeil β))) :=
  {z | z.2 ∈ lazyAltShiftSetShift β hβ z.1.1}

lemma lazyAltShiftDomain_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    lazyAltShiftDomain β hβ = {z | z.2 ∈ lazyAltShiftSetShift β hβ z.1.1} := rfl
@[simp, grind =] lemma mem_lazyAltShiftDomain_iff {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × (ℕ → Fin (maxCeil β))} :
    z ∈ lazyAltShiftDomain β hβ ↔ z.2 ∈ lazyAltShiftSetShift β hβ z.1.1 := .rfl

/-- `lazyAltShiftDomain β hβ` is closed in `Fin p × (ℕ → Fin (maxCeil β))`. -/
theorem isClosed_lazyAltShiftDomain (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    IsClosed (lazyAltShiftDomain β hβ) := by
  have heq : lazyAltShiftDomain β hβ =
      ⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ lazyAltShiftSetShift β hβ i.1 := by ext ⟨i, w⟩; simp
  rw [heq]; exact isClosed_iUnion_of_finite fun i ↦ (isClosed_discrete _).prod isClosed_closure

/-- `lazyAltShiftDomain β hβ` is measurable in `Fin p × (ℕ → Fin (maxCeil β))`. -/
theorem measurableSet_lazyAltShiftDomain (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    MeasurableSet (lazyAltShiftDomain β hβ) :=
  (isClosed_lazyAltShiftDomain β hβ).measurableSet

lemma ceil_cyclicBase_sub_one_sub_lt_maxCeil {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (k d : ℕ) :
    Nat.ceil (cyclicBase β k) - 1 - d < maxCeil β :=
  lt_of_le_of_lt (Nat.sub_le _ _)
    (lt_of_lt_of_le (Nat.sub_lt (Nat.ceil_pos.mpr (cyclicBase_pos hβ k)) zero_lt_one)
      (ceil_cyclicBase_le_maxCeil β k))

/-- The digit-reflection map $\theta_{\boldsymbol{\beta}}(i, w) =
(i, n \mapsto \lceil \beta_{i + n} \rceil - 1 - w_n)$ relating the greedy and lazy
$\boldsymbol{\beta}$-shifts. -/
noncomputable def altShiftReflect (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × (ℕ → Fin (maxCeil β))) : Fin p × (ℕ → Fin (maxCeil β)) :=
  (z.1, fun n ↦
    ⟨Nat.ceil (cyclicBase β (z.1.1 + n)) - 1 - (z.2 n).1,
      ceil_cyclicBase_sub_one_sub_lt_maxCeil hβ (z.1.1 + n) (z.2 n).1⟩)

lemma altShiftReflect_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × (ℕ → Fin (maxCeil β))) :
    altShiftReflect β hβ z =
      (z.1, fun n ↦
        ⟨Nat.ceil (cyclicBase β (z.1.1 + n)) - 1 - (z.2 n).1,
          ceil_cyclicBase_sub_one_sub_lt_maxCeil hβ (z.1.1 + n) (z.2 n).1⟩) := rfl
@[simp, grind =] lemma altShiftReflect_fst (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × (ℕ → Fin (maxCeil β))) : (altShiftReflect β hβ z).1 = z.1 := rfl
@[simp, grind =] lemma altShiftReflect_snd_val (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × (ℕ → Fin (maxCeil β))) (n : ℕ) :
    ((altShiftReflect β hβ z).2 n).1 = Nat.ceil (cyclicBase β (z.1.1 + n)) - 1 - (z.2 n).1 := rfl

/-- `altShiftReflect β hβ` is continuous on `Fin p × (ℕ → Fin (maxCeil β))`. -/
theorem continuous_altShiftReflect (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Continuous (altShiftReflect β hβ) :=
  continuous_fst.prodMk (continuous_of_fin_prod _ fun i ↦ continuous_pi fun n ↦
    (continuous_of_discreteTopology
      (f := fun d : Fin (maxCeil β) ↦ (⟨Nat.ceil (cyclicBase β (i.1 + n)) - 1 - d.1,
        ceil_cyclicBase_sub_one_sub_lt_maxCeil hβ (i.1 + n) d.1⟩ : Fin (maxCeil β)))).comp
      (continuous_apply n))

/-- `altShiftReflect β hβ` is measurable on `Fin p × (ℕ → Fin (maxCeil β))`. -/
theorem measurable_altShiftReflect (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measurable (altShiftReflect β hβ) :=
  (continuous_altShiftReflect β hβ).measurable

private lemma digit_lt_ceil_of_closure {β : Fin p → ℝ} (i n : ℕ)
    {S : Set (ℕ → Fin (maxCeil β))} (hS : ∀ u ∈ S, (u n).1 < Nat.ceil (cyclicBase β (i + n)))
    {w : ℕ → Fin (maxCeil β)} (hw : w ∈ closure S) :
    (w n).1 < Nat.ceil (cyclicBase β (i + n)) :=
  closure_minimal (t := (fun u : ℕ → Fin (maxCeil β) ↦ u n) ⁻¹'
      {d | d.1 < Nat.ceil (cyclicBase β (i + n))}) hS
    ((isClosed_discrete _).preimage (continuous_apply n)) hw

private lemma altShiftReflect_greedyAltWordShift {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (i : Fin p)
    {x : ℝ} (hx : x ∈ Ico 0 1) :
    (altShiftReflect β hβ (i, greedyAltWordShift β hβ i.1 x)).2 =
      lazyAltWordShift β hβ i.1 (altMaxValue (shiftBase β i.1) - x) := by
  have hx_ext : x ∈ Ico 0 (altMaxValue (shiftBase β i.1)) :=
    ⟨hx.1, hx.2.trans_le (one_le_altMaxValue (shiftBase_one_lt hβ i.1))⟩
  have hy : altMaxValue (shiftBase β i.1) - x ∈ Ioc 0 (altMaxValue (shiftBase β i.1)) :=
    ⟨by linarith [hx_ext.2], by linarith [hx.1]⟩
  ext n
  rw [altShiftReflect_snd_val, greedyAltWordShift_val hβ i.1 hx.1 n,
    lazyAltWordShift_val hβ i.1 hy n,
    lazyAltDigit_sub_eq_ceil_sub_one_sub_greedyDigit (shiftBase_one_lt hβ i.1) hx_ext n,
    cyclicBase_shiftBase]

private lemma altShiftReflect_lazyAltWordShift {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (i : Fin p)
    {x : ℝ} (hx : x ∈ Ioc (altMaxValue (shiftBase β i.1) - 1) (altMaxValue (shiftBase β i.1))) :
    (altShiftReflect β hβ (i, lazyAltWordShift β hβ i.1 x)).2 =
      greedyAltWordShift β hβ i.1 (altMaxValue (shiftBase β i.1) - x) := by
  have hx_dom : x ∈ Ioc 0 (altMaxValue (shiftBase β i.1)) :=
    ⟨(sub_nonneg.mpr (one_le_altMaxValue (shiftBase_one_lt hβ i.1))).trans_lt hx.1, hx.2⟩
  ext n
  rw [altShiftReflect_snd_val, lazyAltWordShift_val hβ i.1 hx_dom n,
    greedyAltWordShift_val hβ i.1 (by linarith [hx.2]) n,
    greedyDigit_sub_eq_ceil_sub_one_sub_lazyAltDigit (shiftBase_one_lt hβ i.1) hx_dom n,
    cyclicBase_shiftBase]

lemma mapsTo_altShiftReflect_altShiftDomain (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    MapsTo (altShiftReflect β hβ) (altShiftDomain β hβ) (lazyAltShiftDomain β hβ) := by
  rintro ⟨i, w⟩ hw; rw [mem_altShiftDomain_iff] at hw
  rw [mem_lazyAltShiftDomain_iff, altShiftReflect_fst]; dsimp only at hw ⊢
  have hg : Continuous fun u : ℕ → Fin (maxCeil β) ↦ (altShiftReflect β hβ (i, u)).2 :=
    continuous_snd.comp
      ((continuous_altShiftReflect β hβ).comp (continuous_const.prodMk continuous_id))
  refine closure_mono ?_ (image_closure_subset_closure_image hg ⟨w, hw, rfl⟩)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨altMaxValue (shiftBase β i.1) - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩,
    (altShiftReflect_greedyAltWordShift hβ i hx).symm⟩

lemma mapsTo_altShiftReflect_lazyAltShiftDomain (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    MapsTo (altShiftReflect β hβ) (lazyAltShiftDomain β hβ) (altShiftDomain β hβ) := by
  rintro ⟨i, w⟩ hw; rw [mem_lazyAltShiftDomain_iff] at hw
  rw [mem_altShiftDomain_iff, altShiftReflect_fst]; dsimp only at hw ⊢
  have hg : Continuous fun u : ℕ → Fin (maxCeil β) ↦ (altShiftReflect β hβ (i, u)).2 :=
    continuous_snd.comp
      ((continuous_altShiftReflect β hβ).comp (continuous_const.prodMk continuous_id))
  refine closure_mono ?_ (image_closure_subset_closure_image hg ⟨w, hw, rfl⟩)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨altMaxValue (shiftBase β i.1) - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩,
    (altShiftReflect_lazyAltWordShift hβ i hx).symm⟩

private lemma altShiftReflect_invol_of_lt_ceil {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × (ℕ → Fin (maxCeil β))}
    (hz : ∀ n, (z.2 n).1 < Nat.ceil (cyclicBase β (z.1.1 + n))) :
    altShiftReflect β hβ (altShiftReflect β hβ z) = z := by
  refine Prod.ext rfl ?_; ext n
  rw [altShiftReflect_snd_val, altShiftReflect_fst, altShiftReflect_snd_val]
  have hlt := hz n; have hcpos := Nat.ceil_pos.mpr (cyclicBase_pos hβ (z.1.1 + n)); omega

lemma altShiftReflect_altShiftReflect_of_mem_altShiftDomain {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × (ℕ → Fin (maxCeil β))} (hz : z ∈ altShiftDomain β hβ) :
    altShiftReflect β hβ (altShiftReflect β hβ z) = z :=
  altShiftReflect_invol_of_lt_ceil hβ fun n ↦ digit_lt_ceil_of_closure z.1.1 n
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [greedyAltWordShift_val hβ z.1.1 hx.1 n, ← cyclicBase_shiftBase]
      exact greedyDigit_lt_ceil (cyclicBase_one_lt (shiftBase_one_lt hβ z.1.1)) hx.1 n) hz

lemma altShiftReflect_altShiftReflect_of_mem_lazyAltShiftDomain {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × (ℕ → Fin (maxCeil β))} (hz : z ∈ lazyAltShiftDomain β hβ) :
    altShiftReflect β hβ (altShiftReflect β hβ z) = z :=
  altShiftReflect_invol_of_lt_ceil hβ fun n ↦ digit_lt_ceil_of_closure z.1.1 n
    (by
      rintro _ ⟨x, hx, rfl⟩
      have hx_dom : x ∈ Ioc 0 (altMaxValue (shiftBase β z.1.1)) :=
        ⟨(sub_nonneg.mpr (one_le_altMaxValue (shiftBase_one_lt hβ z.1.1))).trans_lt hx.1, hx.2⟩
      rw [lazyAltWordShift_val hβ z.1.1 hx_dom n, ← cyclicBase_shiftBase]
      exact lazyAltDigit_lt_ceil (shiftBase_one_lt hβ z.1.1) hx_dom n) hz

/-- Homeomorphism `altShiftDomain β hβ ≃ₜ lazyAltShiftDomain β hβ` induced by
`altShiftReflect β hβ`. -/
noncomputable def altShiftReflectHomeomorph (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    altShiftDomain β hβ ≃ₜ lazyAltShiftDomain β hβ where
  toFun z := ⟨altShiftReflect β hβ z.1, mapsTo_altShiftReflect_altShiftDomain β hβ z.2⟩
  invFun z := ⟨altShiftReflect β hβ z.1, mapsTo_altShiftReflect_lazyAltShiftDomain β hβ z.2⟩
  left_inv z := Subtype.ext (altShiftReflect_altShiftReflect_of_mem_altShiftDomain hβ z.2)
  right_inv z := Subtype.ext (altShiftReflect_altShiftReflect_of_mem_lazyAltShiftDomain hβ z.2)
  continuous_toFun := ((continuous_altShiftReflect β hβ).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_altShiftReflect β hβ).comp continuous_subtype_val).subtype_mk _

@[simp] lemma altShiftReflectHomeomorph_apply (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : altShiftDomain β hβ) :
    ((altShiftReflectHomeomorph β hβ z) : Fin p × (ℕ → Fin (maxCeil β))) =
      altShiftReflect β hβ z.1 := rfl
@[simp] lemma altShiftReflectHomeomorph_symm_apply (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : lazyAltShiftDomain β hβ) :
    (((altShiftReflectHomeomorph β hβ).symm z) : Fin p × (ℕ → Fin (maxCeil β))) =
      altShiftReflect β hβ z.1 := rfl

/-- Measurable equivalence `altShiftDomain β hβ ≃ᵐ lazyAltShiftDomain β hβ` induced by
`altShiftReflect β hβ`. -/
noncomputable def altShiftReflectMeasurableEquiv (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    altShiftDomain β hβ ≃ᵐ lazyAltShiftDomain β hβ where
  toFun z := ⟨altShiftReflect β hβ z.1, mapsTo_altShiftReflect_altShiftDomain β hβ z.2⟩
  invFun z := ⟨altShiftReflect β hβ z.1, mapsTo_altShiftReflect_lazyAltShiftDomain β hβ z.2⟩
  left_inv z := Subtype.ext (altShiftReflect_altShiftReflect_of_mem_altShiftDomain hβ z.2)
  right_inv z := Subtype.ext (altShiftReflect_altShiftReflect_of_mem_lazyAltShiftDomain hβ z.2)
  measurable_toFun := ((measurable_altShiftReflect β hβ).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := ((measurable_altShiftReflect β hβ).comp measurable_subtype_coe).subtype_mk

@[simp] lemma altShiftReflectMeasurableEquiv_apply (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : altShiftDomain β hβ) :
    ((altShiftReflectMeasurableEquiv β hβ z) : Fin p × (ℕ → Fin (maxCeil β))) =
      altShiftReflect β hβ z.1 := rfl
@[simp] lemma altShiftReflectMeasurableEquiv_symm_apply (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : lazyAltShiftDomain β hβ) :
    (((altShiftReflectMeasurableEquiv β hβ).symm z) : Fin p × (ℕ → Fin (maxCeil β))) =
      altShiftReflect β hβ z.1 := rfl

/-- Commutation $\theta_{\boldsymbol{\beta}} \circ \sigma_p = \sigma_p \circ
\theta_{\boldsymbol{\beta}}$. -/
theorem altShiftReflect_comp_altShiftMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × (ℕ → Fin (maxCeil β))) :
    altShiftReflect β hβ (altShiftMap z) = altShiftMap (altShiftReflect β hβ z) := by
  rcases z with ⟨i, w⟩; refine Prod.ext rfl ?_; ext n
  rw [altShiftMap_apply, altShiftReflect_snd_val, altShiftMap_def]; dsimp only
  rw [wordShift_apply, wordShift_apply, altShiftReflect_snd_val]
  have hcb : cyclicBase β ((i + 1).1 + n) = cyclicBase β (i.1 + (n + 1)) := by
    rw [← cyclicBase_mod β ((i + 1).1 + n), ← cyclicBase_mod β (i.1 + (n + 1)),
      Fin.val_add, Fin.val_one']
    congr 1; rw [Nat.mod_add_mod, add_right_comm, Nat.add_mod_mod, add_assoc]
  rw [hcb]

/-- `altShiftMap` maps `lazyAltShiftDomain β hβ` into itself. -/
theorem mapsTo_altShiftMap_lazyAltShiftDomain {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    MapsTo (altShiftMap (p := p)) (lazyAltShiftDomain β hβ) (lazyAltShiftDomain β hβ) := by
  intro z hz
  have h := mapsTo_altShiftReflect_altShiftDomain β hβ
    (mapsTo_altShiftMap_altShiftDomain hβ (mapsTo_altShiftReflect_lazyAltShiftDomain β hβ hz))
  rwa [altShiftReflect_comp_altShiftMap,
    altShiftReflect_altShiftReflect_of_mem_lazyAltShiftDomain hβ hz] at h

/-- For $(i, x) \in \bigcup_{j=0}^{p-1} (\{j\} \times
(x_{\boldsymbol{\beta}^{(j)}} - 1, x_{\boldsymbol{\beta}^{(j)}}])$, the composition
$\theta_{\boldsymbol{\beta}} \circ \psi_{\boldsymbol{\beta}} \circ \phi_{\boldsymbol{\beta}}^{-1}$
recovers the lazy $\boldsymbol{\beta}^{(i)}$-expansion $(i, \ell_{\boldsymbol{\beta}^{(i)}}(x))$. -/
theorem altShiftReflect_comp_altCodingMap_comp_altConjMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    {z : Fin p × ℝ} (hz : z ∈ lazyAltCoreDomain β) :
    altShiftReflect β hβ (altCodingMap β hβ (altConjMap β z)) =
      (z.1, lazyAltWordShift β hβ z.1.1 z.2) := by
  rcases z with ⟨i, x⟩; rw [mem_lazyAltCoreDomain_iff] at hz
  rw [altConjMap_apply, altCodingMap_apply]; refine Prod.ext rfl ?_
  have hy : altMaxValue (shiftBase β i.1) - x ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [altShiftReflect_greedyAltWordShift hβ i hy, sub_sub_cancel]
end LazyBetaShiftAndReflection

end Papers.arxiv_2102_08627
