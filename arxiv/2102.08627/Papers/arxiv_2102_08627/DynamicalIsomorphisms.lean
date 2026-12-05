/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2102_08627.AlternateBaseDynamics
public import Papers.arxiv_2102_08627.ShiftAndConjugacy

import Mathlib.MeasureTheory.Function.Floor

/-!
# Dynamical Isomorphisms for Extended Greedy, Lazy, and Shift Alternate-Base Systems

Formalizes Sections 4.2, 5, and 6 (and the extended density remark of Section 4.3) of
É. Charlier, C. Cisternino, and K. Dajani, *Dynamical behavior of alternate base expansions*
(`arXiv:2102.08627v1`): fibered subtype $\sigma$-algebras ($\mathcal{T}_{\boldsymbol{\beta}}$,
$\mathcal{L}_{\boldsymbol{\beta}}$, $\mathcal{L}_{\boldsymbol{\beta}}'$,
$\mathcal{G}_{\boldsymbol{\beta}}$, $\mathcal{G}_{\boldsymbol{\beta}}'$), the extended greedy
system and its Radon–Nikodym density, the greedy–lazy dynamical isomorphisms on the extended and
restricted lazy domains, and the measurable dynamical isomorphisms with the alternate-base
$\boldsymbol{\beta}$-shift, the single real-base $\beta$-shift, and the lazy
$\boldsymbol{\beta}$-shift.

## Main declarations
- `Papers.«arxiv-2102.08627».measurableSet_fiberSubtype_iff`,
  `Papers.«arxiv-2102.08627».measurableSet_extGreedyAltDomain`.
- `Papers.«arxiv-2102.08627».extAltBetaSubMap`, `Papers.«arxiv-2102.08627».greedyToExtIncl`,
  `Papers.«arxiv-2102.08627».extToGreedyRetract`,
  `Papers.«arxiv-2102.08627».extAltInvMeasure`, `Papers.«arxiv-2102.08627».extAltLebMeasure`,
  `Papers.«arxiv-2102.08627».isMeasurablyIsomorphic_greedy_extended`,
  `Papers.«arxiv-2102.08627».global_theorem_alternateBase_extended`,
  `Papers.«arxiv-2102.08627».extAltInvDensity`,
  `Papers.«arxiv-2102.08627».extAltInvDensity_eq_zero_of_one_le`,
  `Papers.«arxiv-2102.08627».extAltInvMeasure_eq_withDensity`,
  `Papers.«arxiv-2102.08627».rnDeriv_extAltInvMeasure_ae_eq`.
- `Papers.«arxiv-2102.08627».lazyAltBetaSubMap`, `Papers.«arxiv-2102.08627».lazyAltBetaCoreSubMap`,
  `Papers.«arxiv-2102.08627».altConjIcoMeasurableEquiv`,
  `Papers.«arxiv-2102.08627».lazyAltInvMeasure`, `Papers.«arxiv-2102.08627».lazyAltLebMeasure`,
  `Papers.«arxiv-2102.08627».lazyAltCoreInvMeasure`,
  `Papers.«arxiv-2102.08627».lazyAltCoreLebMeasure`,
  `Papers.«arxiv-2102.08627».isomorphism_greedy_lazy`,
  `Papers.«arxiv-2102.08627».global_theorem_lazy_extended`,
  `Papers.«arxiv-2102.08627».isomorphism_greedy_lazy_core`,
  `Papers.«arxiv-2102.08627».global_theorem_lazy_core`.
- `Papers.«arxiv-2102.08627».altShiftSubMap`, `Papers.«arxiv-2102.08627».altCodingSubMap`,
  `Papers.«arxiv-2102.08627».altDecodeSubMap`,
  `Papers.«arxiv-2102.08627».altShiftInvMeasure`, `Papers.«arxiv-2102.08627».altShiftLebMeasure`,
  `Papers.«arxiv-2102.08627».isomorphism_greedy_shift`,
  `Papers.«arxiv-2102.08627».global_theorem_altShift`.
- `Papers.«arxiv-2102.08627».realBetaWord`, `Papers.«arxiv-2102.08627».realBetaExpSet`,
  `Papers.«arxiv-2102.08627».realBetaShiftSet`,
  `Papers.«arxiv-2102.08627».realBetaShiftSubMap`, `Papers.«arxiv-2102.08627».realBetaCodingSubMap`,
  `Papers.«arxiv-2102.08627».realBetaShiftInvMeasure`,
  `Papers.«arxiv-2102.08627».realBetaShiftLebMeasure`,
  `Papers.«arxiv-2102.08627».isomorphism_realBeta_shift`,
  `Papers.«arxiv-2102.08627».global_theorem_realBetaShift`.
- `Papers.«arxiv-2102.08627».lazyAltShiftSubMap`,
  `Papers.«arxiv-2102.08627».lazyAltShiftInvMeasure`,
  `Papers.«arxiv-2102.08627».lazyAltShiftLebMeasure`,
  `Papers.«arxiv-2102.08627».isomorphism_greedyShift_lazyShift`,
  `Papers.«arxiv-2102.08627».global_theorem_lazyAltShift`,
  `Papers.«arxiv-2102.08627».lazyAltCodingSubMap`,
  `Papers.«arxiv-2102.08627».coe_lazyAltCodingSubMap`,
  `Papers.«arxiv-2102.08627».isomorphism_lazyCore_lazyShift`.

## Source correspondence
Corresponds to `Charlier-Cisternino-Dajani.tex`
(`arXiv:2102.08627v1`):
- Section 4.2 (`Thm : GlobalTheoremAlternateBaseExtended`, line 1162) & Section 4.3 (line 1305):
  `extAltInvMeasure`, `extAltLebMeasure`, `isMeasurablyIsomorphic_greedy_extended`,
  `global_theorem_alternateBase_extended`, `extAltInvDensity`,
  `extAltInvDensity_eq_zero_of_one_le`, `extAltInvMeasure_eq_withDensity`,
  `rnDeriv_extAltInvMeasure_ae_eq`.
- Section 5 (`Section : IsoGreedyLazy`, `Thm : IsomorphismLazy`, lines 1396, 1444, 1461):
  `isomorphism_greedy_lazy`, `global_theorem_lazy_extended`, `isomorphism_greedy_lazy_core`,
  `global_theorem_lazy_core`.
- Section 6 (`Section : Shift`, `Thm : AlternateBaseIsomorphism`, lines 1488, 1520, 1542,
  1546–1573): `isomorphism_realBeta_shift`, `global_theorem_realBetaShift`,
  `isomorphism_greedy_shift`, `global_theorem_altShift`, `isomorphism_greedyShift_lazyShift`,
  `global_theorem_lazyAltShift`, `coe_lazyAltCodingSubMap`, `isomorphism_lazyCore_lazyShift`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_08627

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

open Dynamics

/-! ### 0. Fibered subtype $\sigma$-algebras and transport helpers -/
section FiberSubtypeSigmaAlgebra
private lemma measurable_of_fin_prod_real {p : ℕ} {α : Type*} [MeasurableSpace α]
    (f : Fin p × ℝ → α) (hf : ∀ i : Fin p, Measurable fun x : ℝ ↦ f (i, x)) : Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ ((fun x ↦ f (i, x)) ⁻¹' s) := by
    ext ⟨i, x⟩; simp
  rw [heq]; exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hf i hs)
/-- Any fibered subset `{z : Fin p × Y | z.2 ∈ S z.1}` with measurable fibers `S i` is measurable,
and its subtype $\sigma$-algebra consists precisely of unions
$\bigcup_{i=0}^{p-1} (\{i\} \times B_i)$ with measurable $B_i \subseteq S_i$. -/
theorem measurableSet_fiberSubtype_iff {p : ℕ} {Y : Type*} [MeasurableSpace Y]
    {S : Fin p → Set Y} (hS : ∀ i : Fin p, MeasurableSet (S i))
    {A : Set {z : Fin p × Y | z.2 ∈ S z.1}} :
    MeasurableSet A ↔ ∃ B : Fin p → Set Y, (∀ i : Fin p, MeasurableSet (B i) ∧ B i ⊆ S i) ∧
      Subtype.val '' A = ⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ B i := by
  have hD : MeasurableSet {z : Fin p × Y | z.2 ∈ S z.1} := by
    rw [show {z : Fin p × Y | z.2 ∈ S z.1} = ⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ S i by
      ext ⟨i, y⟩; simp]
    exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hS i)
  rw [← (MeasurableEmbedding.subtype_coe hD).measurableSet_image]
  refine ⟨fun hImg ↦ ⟨fun i ↦ Prod.mk i ⁻¹' (Subtype.val '' A), fun i ↦
      ⟨hImg.preimage (measurable_const.prodMk measurable_id), ?_⟩, ?_⟩,
    fun ⟨B, hB, hEq⟩ ↦ hEq ▸
      MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hB i).1⟩
  · rintro y ⟨⟨⟨j, x⟩, hj⟩, _, hEq⟩; cases hEq; exact hj
  · ext ⟨i, y⟩; simp
private def sysPkg {X : Type*} [MeasurableSpace X] (T : X → X) (μ lam : Measure X)
    (h : ℝ≥0∞) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ (μ ≪ lam ∧ lam ≪ μ) ∧ Ergodic T μ ∧
    (∀ ρ : Measure X, IsProbabilityMeasure ρ → ρ ≪ lam → MeasurePreserving T ρ ρ → ρ = μ) ∧
    kolmogorovSinaiEntropy T μ = h
private lemma transport_along_leftInverse {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] {T : X → X} {S : Y → Y} {μ lam : Measure X} {h : ℝ≥0∞}
    {φ : X → Y} {π : Y → X} (hφ : Measurable φ) (hπ : Measurable π) (hleft : ∀ x, π (φ x) = x)
    (hconj : ∀ x, φ (T x) = S (φ x)) (hS : Measurable S) (hpkg : sysPkg T μ lam h) :
    IsMeasurablyIsomorphic T μ S (μ.map φ) ∧ sysPkg S (μ.map φ) (lam.map φ) h := by
  obtain ⟨hprob₀, hmp₀, hequiv₀, herg₀, huniq₀, hent₀⟩ := hpkg
  have : IsProbabilityMeasure μ := hprob₀
  obtain ⟨hprob, hmp, hiso, hequiv, herg, hent, huniq⟩ :=
    transport_system_of_leftInverse hφ hπ hleft hconj hS hmp₀ herg₀ hequiv₀.1 hequiv₀.2 huniq₀
  exact ⟨hiso, hprob, hmp, hequiv, herg, huniq, hent.trans hent₀⟩
private lemma transport_along_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {S : Y → Y} {μ lam : Measure X} {h : ℝ≥0∞} (e : X ≃ᵐ Y)
    (hconj : ∀ x, e (T x) = S (e x)) (hS : Measurable S) (hpkg : sysPkg T μ lam h) :
    IsMeasurablyIsomorphic T μ S (μ.map e) ∧ sysPkg S (μ.map e) (lam.map e) h := by
  obtain ⟨hprob₀, hmp₀, hequiv₀, herg₀, huniq₀, hent₀⟩ := hpkg
  have : IsProbabilityMeasure μ := hprob₀
  obtain ⟨hprob, hmp, hiso, hequiv, herg, hent, huniq⟩ :=
    transport_system_of_measurableEquiv e hconj hS hmp₀ herg₀ hequiv₀.1 hequiv₀.2 huniq₀
  exact ⟨hiso, hprob, hmp, hequiv, herg, huniq, hent.trans hent₀⟩
end FiberSubtypeSigmaAlgebra

/-! ### 1. Extended greedy dynamical system (Section 4.2 & Section 4.3 Remark) -/
section ExtendedGreedySystem
variable {p : ℕ} [NeZero p]
/-- `extGreedyAltDomain β` is measurable in `Fin p × ℝ`. -/
theorem measurableSet_extGreedyAltDomain (β : Fin p → ℝ) :
    MeasurableSet (extGreedyAltDomain β) := by
  rw [show extGreedyAltDomain β =
      ⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ Ico 0 (altMaxValue (shiftBase β i.1)) by ext ⟨i, x⟩; simp]
  exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod measurableSet_Ico
lemma measurable_extAltBetaMap (β : Fin p → ℝ) : Measurable (extAltBetaMap β) := by
  refine measurable_of_fin_prod_real _ fun i ↦ measurable_const.prodMk ?_
  have hfun : (fun x : ℝ ↦ extBetaMap (β i) x) =
      fun x ↦ if x < 1 then betaMap (β i) x else β i * x - ((Nat.ceil (β i) - 1 : ℕ) : ℝ) :=
    funext (extBetaMap_def (β i))
  rw [hfun]; exact Measurable.ite measurableSet_Iio (measurable_betaMap (β i)) (by fun_prop)
/-- Subtype restriction of the extended greedy transformation $T_{\boldsymbol{\beta}}$ to
`extGreedyAltDomain β`. -/
noncomputable def extAltBetaSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : extGreedyAltDomain β) : extGreedyAltDomain β :=
  ⟨extAltBetaMap β z.1, mapsTo_extAltBetaMap_extGreedyAltDomain hβ z.2⟩
lemma extAltBetaSubMap_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : extGreedyAltDomain β) :
    (extAltBetaSubMap β hβ z : Fin p × ℝ) = extAltBetaMap β z.1 := rfl
@[simp] lemma coe_extAltBetaSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : extGreedyAltDomain β) :
    (extAltBetaSubMap β hβ z : Fin p × ℝ) = extAltBetaMap β z.1 := rfl
lemma measurable_extAltBetaSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measurable (extAltBetaSubMap β hβ) :=
  ((measurable_extAltBetaMap β).comp measurable_subtype_coe).subtype_mk
/-- Measurable inclusion of `Fin p × Set.Ico (0 : ℝ) 1` into `extGreedyAltDomain β`. -/
noncomputable def greedyToExtIncl (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × Ico (0 : ℝ) 1) : extGreedyAltDomain β :=
  ⟨(z.1, z.2.1), mem_extGreedyAltDomain_iff.mpr
    ⟨z.2.2.1, z.2.2.2.trans_le (one_le_altMaxValue (shiftBase_one_lt hβ z.1.1))⟩⟩
lemma greedyToExtIncl_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : Fin p × Ico (0 : ℝ) 1) :
    (greedyToExtIncl β hβ z : Fin p × ℝ) = (z.1, z.2.1) := rfl
@[simp] lemma coe_greedyToExtIncl (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : Fin p × Ico (0 : ℝ) 1) :
    (greedyToExtIncl β hβ z : Fin p × ℝ) = (z.1, z.2.1) := rfl
lemma measurable_greedyToExtIncl (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measurable (greedyToExtIncl β hβ) :=
  (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)).subtype_mk
/-- Measurable retraction from `extGreedyAltDomain β` onto `Fin p × Set.Ico (0 : ℝ) 1`. -/
noncomputable def extToGreedyRetract (β : Fin p → ℝ)
    (w : extGreedyAltDomain β) : Fin p × Ico (0 : ℝ) 1 :=
  (w.1.1, ⟨(Ico (0 : ℝ) 1).indicator id w.1.2, (Classical.em (w.1.2 ∈ Ico (0 : ℝ) 1)).elim
    (fun hy ↦ (indicator_of_mem hy id).symm ▸ hy)
    (fun hy ↦ (indicator_of_notMem hy id).symm ▸ ⟨le_rfl, zero_lt_one⟩)⟩)
lemma extToGreedyRetract_def (β : Fin p → ℝ) (w : extGreedyAltDomain β) :
    (extToGreedyRetract β w).1 = w.1.1 ∧
      ((extToGreedyRetract β w).2 : ℝ) = (Ico (0 : ℝ) 1).indicator id w.1.2 := ⟨rfl, rfl⟩
lemma measurable_extToGreedyRetract (β : Fin p → ℝ) : Measurable (extToGreedyRetract β) :=
  (measurable_fst.comp measurable_subtype_coe).prodMk
    (((measurable_id.indicator measurableSet_Ico).comp
      (measurable_snd.comp measurable_subtype_coe)).subtype_mk)
@[simp] lemma extToGreedyRetract_greedyToExtIncl (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × Ico (0 : ℝ) 1) : extToGreedyRetract β (greedyToExtIncl β hβ z) = z :=
  Prod.ext rfl (Subtype.ext (indicator_of_mem z.2.2 id))
lemma injective_greedyToExtIncl (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Injective (greedyToExtIncl β hβ) :=
  LeftInverse.injective (extToGreedyRetract_greedyToExtIncl β hβ)
lemma greedyToExtIncl_altBetaIcoMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × Ico (0 : ℝ) 1) :
    greedyToExtIncl β hβ (altBetaIcoMap β z) = extAltBetaSubMap β hβ (greedyToExtIncl β hβ z) := by
  rcases z with ⟨i, x⟩; apply Subtype.ext
  rw [coe_greedyToExtIncl, coe_extAltBetaSubMap, coe_greedyToExtIncl,
    extAltBetaMap_eq_altBetaMap_of_lt_one β x.2.2, altBetaIcoMap_apply, altBetaMap_apply,
    coe_restrictIcoMap_of_mem (betaMap_mem_Ico _ _)]
/-- Extended $T_{\boldsymbol{\beta}}$-invariant measure $\mu_{\boldsymbol{\beta}}(A) =
\mu_{\boldsymbol{\beta}}(A \cap ([\![0, p - 1]\!] \times [0, 1)))$ on
$\mathcal{T}_{\boldsymbol{\beta}}$. -/
noncomputable def extAltInvMeasure (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measure (extGreedyAltDomain β) := (altInvMeasure β hβ).map (greedyToExtIncl β hβ)
lemma extAltInvMeasure_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    extAltInvMeasure β hβ = (altInvMeasure β hβ).map (greedyToExtIncl β hβ) := rfl
@[simp] lemma extAltInvMeasure_apply {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {A : Set (extGreedyAltDomain β)} (hA : MeasurableSet A) :
    extAltInvMeasure β hβ A = altInvMeasure β hβ (greedyToExtIncl β hβ ⁻¹' A) :=
  Measure.map_apply (measurable_greedyToExtIncl β hβ) hA
/-- Extended $p$-Lebesgue measure $\lambda_p(A) =
\lambda_p(A \cap ([\![0, p - 1]\!] \times [0, 1)))$ on $\mathcal{T}_{\boldsymbol{\beta}}$. -/
noncomputable def extAltLebMeasure (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measure (extGreedyAltDomain β) := (altLebMeasure p).map (greedyToExtIncl β hβ)
lemma extAltLebMeasure_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    extAltLebMeasure β hβ = (altLebMeasure p).map (greedyToExtIncl β hβ) := rfl
@[simp] lemma extAltLebMeasure_apply {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {A : Set (extGreedyAltDomain β)} (hA : MeasurableSet A) :
    extAltLebMeasure β hβ A = altLebMeasure p (greedyToExtIncl β hβ ⁻¹' A) :=
  Measure.map_apply (measurable_greedyToExtIncl β hβ) hA
/-- Measurable isomorphism between the unit-interval greedy system and the extended greedy system
on $\bigcup_{i=0}^{p-1} (\{i\} \times [0, x_{\boldsymbol{\beta}^{(i)}}))$. -/
theorem isMeasurablyIsomorphic_greedy_extended {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsMeasurablyIsomorphic (altBetaIcoMap β) (altInvMeasure β hβ)
      (extAltBetaSubMap β hβ) (extAltInvMeasure β hβ) :=
  (transport_along_leftInverse (measurable_greedyToExtIncl β hβ) (measurable_extToGreedyRetract β)
    (extToGreedyRetract_greedyToExtIncl β hβ) (greedyToExtIncl_altBetaIcoMap β hβ)
    (measurable_extAltBetaSubMap β hβ) (global_theorem_alternateBase hβ)).1
/-- **Global theorem for the extended greedy $\boldsymbol{\beta}$-transformation**:
`extAltInvMeasure β hβ` is the unique $T_{\boldsymbol{\beta}}$-invariant probability measure on
$\mathcal{T}_{\boldsymbol{\beta}}$ absolutely continuous with respect to `extAltLebMeasure β hβ`,
equivalent to it, ergodic, with entropy $\frac{1}{p} \log(\beta_{p-1} \cdots \beta_0)$. -/
theorem global_theorem_alternateBase_extended {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsProbabilityMeasure (extAltInvMeasure β hβ) ∧
      MeasurePreserving (extAltBetaSubMap β hβ) (extAltInvMeasure β hβ) (extAltInvMeasure β hβ) ∧
      (extAltInvMeasure β hβ ≪ extAltLebMeasure β hβ ∧
        extAltLebMeasure β hβ ≪ extAltInvMeasure β hβ) ∧
      Ergodic (extAltBetaSubMap β hβ) (extAltInvMeasure β hβ) ∧
      (∀ ρ : Measure (extGreedyAltDomain β), IsProbabilityMeasure ρ →
        ρ ≪ extAltLebMeasure β hβ → MeasurePreserving (extAltBetaSubMap β hβ) ρ ρ →
          ρ = extAltInvMeasure β hβ) ∧
      kolmogorovSinaiEntropy (extAltBetaSubMap β hβ) (extAltInvMeasure β hβ) =
        ENNReal.ofReal ((p : ℝ)⁻¹ * Real.log (∏ i : Fin p, β i)) :=
  (transport_along_leftInverse (measurable_greedyToExtIncl β hβ) (measurable_extToGreedyRetract β)
    (extToGreedyRetract_greedyToExtIncl β hβ) (greedyToExtIncl_altBetaIcoMap β hβ)
    (measurable_extAltBetaSubMap β hβ) (global_theorem_alternateBase hβ)).2
/-- Extended density function on `extGreedyAltDomain β` matching the sum-of-slice-indicators
formula $\sum_{i=0}^{p-1} (\frac{d\mu_{\boldsymbol{\beta}, i}}{d\lambda} \circ \pi_2) \cdot
\chi_{\{i\} \times [0, 1)}$ for `extAltInvMeasure β hβ` with respect to `extAltLebMeasure β hβ`,
vanishing identically for second coordinate `≥ 1`. -/
noncomputable def extAltInvDensity (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (w : extGreedyAltDomain β) : ℝ≥0∞ :=
  ∑ i : Fin p, {u : extGreedyAltDomain β | u.1.1 = i ∧ u.1.2 < 1}.indicator
    (fun u ↦ (altFiberMeasure β hβ i).rnDeriv (restrictIcoMeasure (volume : Measure ℝ))
      (extToGreedyRetract β u).2) w
lemma extAltInvDensity_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (w : extGreedyAltDomain β) :
    extAltInvDensity β hβ w =
      ∑ i : Fin p, {u : extGreedyAltDomain β | u.1.1 = i ∧ u.1.2 < 1}.indicator
        (fun u ↦ (altFiberMeasure β hβ i).rnDeriv (restrictIcoMeasure (volume : Measure ℝ))
          (extToGreedyRetract β u).2) w := rfl
@[simp] lemma extAltInvDensity_eq_zero_of_one_le {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {w : extGreedyAltDomain β} (hw : 1 ≤ w.1.2) :
    extAltInvDensity β hβ w = 0 := by
  rw [extAltInvDensity_def]
  exact Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem
    (s := {u : extGreedyAltDomain β | u.1.1 = i ∧ u.1.2 < 1})
    (fun h ↦ not_lt_of_ge hw h.2) _
lemma extAltInvDensity_greedyToExtIncl (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × Ico (0 : ℝ) 1) :
    extAltInvDensity β hβ (greedyToExtIncl β hβ z) = altInvDensity β hβ z := by
  rcases z with ⟨i, x⟩
  rw [extAltInvDensity_def, altInvDensity_apply, Finset.sum_eq_single i]
  · have hmem : greedyToExtIncl β hβ (i, x) ∈
        {u : extGreedyAltDomain β | u.1.1 = i ∧ u.1.2 < 1} := ⟨rfl, x.2.2⟩
    rw [indicator_of_mem hmem, extToGreedyRetract_greedyToExtIncl]
  · intro j _ hji
    exact indicator_of_notMem
      (s := {u : extGreedyAltDomain β | u.1.1 = j ∧ u.1.2 < 1})
      (fun h ↦ hji (by simpa [coe_greedyToExtIncl] using h.1.symm)) _
  · intro hi; exact absurd (Finset.mem_univ i) hi
lemma measurable_extAltInvDensity (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measurable (extAltInvDensity β hβ) := by
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hS : MeasurableSet {u : extGreedyAltDomain β | u.1.1 = i ∧ u.1.2 < 1} :=
    ((measurableSet_singleton i).preimage (measurable_fst.comp measurable_subtype_coe)).inter
      (measurableSet_Iio.preimage (measurable_snd.comp measurable_subtype_coe))
  exact ((Measure.measurable_rnDeriv _ _).comp
    (measurable_snd.comp (measurable_extToGreedyRetract β))).indicator hS
/-- **Extended density formula on $\mathcal{T}_{\boldsymbol{\beta}}$**: `extAltInvMeasure β hβ`
equals `(extAltLebMeasure β hβ).withDensity (extAltInvDensity β hβ)`. -/
theorem extAltInvMeasure_eq_withDensity {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    extAltInvMeasure β hβ = (extAltLebMeasure β hβ).withDensity (extAltInvDensity β hβ) := by
  refine Measure.ext fun A hA ↦ ?_
  have hφ := measurable_greedyToExtIncl β hβ
  rw [extAltInvMeasure_apply hβ hA, withDensity_apply _ hA, extAltLebMeasure_def,
    setLIntegral_map hA (measurable_extAltInvDensity β hβ) hφ,
    altInvMeasure_eq_withDensity hβ, ← funext (altInvDensity_def β hβ), withDensity_apply _ (hφ hA)]
  refine setLIntegral_congr_fun (hφ hA) fun z _ ↦ ?_
  rw [extAltInvDensity_greedyToExtIncl]
/-- Almost-everywhere Radon–Nikodym derivative of `extAltInvMeasure β hβ` with respect to
`extAltLebMeasure β hβ` on $\mathcal{T}_{\boldsymbol{\beta}}$. -/
theorem rnDeriv_extAltInvMeasure_ae_eq {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    (extAltInvMeasure β hβ).rnDeriv (extAltLebMeasure β hβ) =ᵐ[extAltLebMeasure β hβ]
      extAltInvDensity β hβ := by
  have := isProbabilityMeasure_altLebMeasure (p := p)
  have : IsProbabilityMeasure (extAltLebMeasure β hβ) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_greedyToExtIncl β hβ).aemeasurable).mpr inferInstance
  rw [extAltInvMeasure_eq_withDensity hβ]
  exact Measure.rnDeriv_withDensity (extAltLebMeasure β hβ) (measurable_extAltInvDensity β hβ)
end ExtendedGreedySystem

/-! ### 2. Greedy–lazy dynamical isomorphisms (Section 5) -/
section GreedyLazyIsomorphisms
variable {p : ℕ} [NeZero p]
lemma measurable_lazyAltBetaMap (β : Fin p → ℝ) : Measurable (lazyAltBetaMap β) := by
  refine measurable_of_fin_prod_real _ fun i ↦ ?_
  have hfun : (fun x : ℝ ↦ lazyAltBetaMap β (i, x)) =
      fun x ↦ (i + 1, if x ≤ altMaxValue (shiftBase β i.1) - 1 then β i * x
        else β i * x - (Nat.ceil (β i * x - altMaxValue (shiftBase β (i + 1).1)) : ℝ)) :=
    funext fun x ↦ lazyAltBetaMap_def β (i, x)
  rw [hfun]
  exact measurable_const.prodMk (Measurable.ite measurableSet_Iic (by fun_prop)
    ((measurable_const.mul measurable_id).sub ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (Nat.measurable_ceil.comp ((measurable_const.mul measurable_id).sub measurable_const)))))
/-- Subtype restriction of $L_{\boldsymbol{\beta}}$ to the full lazy domain `lazyAltDomain β`. -/
noncomputable def lazyAltBetaSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : lazyAltDomain β) : lazyAltDomain β :=
  ⟨lazyAltBetaMap β z.1, mapsTo_lazyAltBetaMap_lazyAltDomain hβ z.2⟩
lemma lazyAltBetaSubMap_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : lazyAltDomain β) :
    (lazyAltBetaSubMap β hβ z : Fin p × ℝ) = lazyAltBetaMap β z.1 := rfl
@[simp] lemma coe_lazyAltBetaSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : lazyAltDomain β) :
    (lazyAltBetaSubMap β hβ z : Fin p × ℝ) = lazyAltBetaMap β z.1 := rfl
lemma measurable_lazyAltBetaSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measurable (lazyAltBetaSubMap β hβ) :=
  ((measurable_lazyAltBetaMap β).comp measurable_subtype_coe).subtype_mk
/-- Subtype restriction of $L_{\boldsymbol{\beta}}$ to `lazyAltCoreDomain β`. -/
noncomputable def lazyAltBetaCoreSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : lazyAltCoreDomain β) : lazyAltCoreDomain β :=
  ⟨lazyAltBetaMap β z.1, mapsTo_lazyAltBetaMap_lazyAltCoreDomain hβ z.2⟩
lemma lazyAltBetaCoreSubMap_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : lazyAltCoreDomain β) :
    (lazyAltBetaCoreSubMap β hβ z : Fin p × ℝ) = lazyAltBetaMap β z.1 := rfl
@[simp] lemma coe_lazyAltBetaCoreSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : lazyAltCoreDomain β) : (lazyAltBetaCoreSubMap β hβ z : Fin p × ℝ) = lazyAltBetaMap β z.1 :=
  rfl
lemma measurable_lazyAltBetaCoreSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measurable (lazyAltBetaCoreSubMap β hβ) :=
  ((measurable_lazyAltBetaMap β).comp measurable_subtype_coe).subtype_mk
/-- Measurable equivalence `Fin p × Set.Ico (0 : ℝ) 1 ≃ᵐ lazyAltCoreDomain β` induced by
$\phi_{\boldsymbol{\beta}}$. -/
noncomputable def altConjIcoMeasurableEquiv (β : Fin p → ℝ) :
    Fin p × Ico (0 : ℝ) 1 ≃ᵐ lazyAltCoreDomain β :=
  (greedyAltDomainEquiv p).trans (altConjCoreMeasurableEquiv β)
@[simp] lemma coe_altConjIcoMeasurableEquiv (β : Fin p → ℝ) (z : Fin p × Ico (0 : ℝ) 1) :
    ((altConjIcoMeasurableEquiv β z) : Fin p × ℝ) = altConjMap β (z.1, z.2.1) := rfl
@[simp] lemma altConjIcoMeasurableEquiv_symm_fst (β : Fin p → ℝ) (z : lazyAltCoreDomain β) :
    ((altConjIcoMeasurableEquiv β).symm z).1 = z.1.1 := rfl
@[simp] lemma altConjIcoMeasurableEquiv_symm_snd_coe (β : Fin p → ℝ) (z : lazyAltCoreDomain β) :
    (((altConjIcoMeasurableEquiv β).symm z).2 : ℝ) = (altConjMap β z.1).2 := rfl
/-- Invariant probability measure $\mu_{\boldsymbol{\beta}} \circ \phi_{\boldsymbol{\beta}}^{-1}$
on `lazyAltDomain β` ($\mathcal{L}_{\boldsymbol{\beta}}$). -/
noncomputable def lazyAltInvMeasure (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measure (lazyAltDomain β) := (extAltInvMeasure β hβ).map (altConjMeasurableEquiv β)
lemma lazyAltInvMeasure_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    lazyAltInvMeasure β hβ = (extAltInvMeasure β hβ).map (altConjMeasurableEquiv β) := rfl
/-- Pushforward reference measure $\lambda_p \circ \phi_{\boldsymbol{\beta}}^{-1}$ on
`lazyAltDomain β` ($\mathcal{L}_{\boldsymbol{\beta}}$). -/
noncomputable def lazyAltLebMeasure (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measure (lazyAltDomain β) := (extAltLebMeasure β hβ).map (altConjMeasurableEquiv β)
lemma lazyAltLebMeasure_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    lazyAltLebMeasure β hβ = (extAltLebMeasure β hβ).map (altConjMeasurableEquiv β) := rfl
/-- Invariant probability measure $\mu_{\boldsymbol{\beta}} \circ \phi_{\boldsymbol{\beta}}^{-1}$
on `lazyAltCoreDomain β` ($\mathcal{L}_{\boldsymbol{\beta}}'$). -/
noncomputable def lazyAltCoreInvMeasure (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measure (lazyAltCoreDomain β) := (altInvMeasure β hβ).map (altConjIcoMeasurableEquiv β)
lemma lazyAltCoreInvMeasure_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    lazyAltCoreInvMeasure β hβ = (altInvMeasure β hβ).map (altConjIcoMeasurableEquiv β) := rfl
/-- Pushforward reference measure $\lambda_p \circ \phi_{\boldsymbol{\beta}}^{-1}$ on
`lazyAltCoreDomain β` ($\mathcal{L}_{\boldsymbol{\beta}}'$). -/
noncomputable def lazyAltCoreLebMeasure (β : Fin p → ℝ) : Measure (lazyAltCoreDomain β) :=
  (altLebMeasure p).map (altConjIcoMeasurableEquiv β)
lemma lazyAltCoreLebMeasure_def (β : Fin p → ℝ) :
    lazyAltCoreLebMeasure β = (altLebMeasure p).map (altConjIcoMeasurableEquiv β) := rfl
/-- Exact conjugacy $\phi_{\boldsymbol{\beta}} \circ T_{\boldsymbol{\beta}} =
L_{\boldsymbol{\beta}} \circ \phi_{\boldsymbol{\beta}}$ on `extGreedyAltDomain β`. -/
theorem altConjMeasurableEquiv_extAltBetaSubMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    (z : extGreedyAltDomain β) : altConjMeasurableEquiv β (extAltBetaSubMap β hβ z) =
      lazyAltBetaSubMap β hβ (altConjMeasurableEquiv β z) :=
  Subtype.ext (altConjMap_comp_extAltBetaMap hβ z.2)
/-- Exact conjugacy $\phi_{\boldsymbol{\beta}} \circ T_{\boldsymbol{\beta}} =
L_{\boldsymbol{\beta}} \circ \phi_{\boldsymbol{\beta}}$ on `Fin p × Set.Ico (0 : ℝ) 1`. -/
theorem altConjIcoMeasurableEquiv_altBetaIcoMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    (z : Fin p × Ico (0 : ℝ) 1) : altConjIcoMeasurableEquiv β (altBetaIcoMap β z) =
      lazyAltBetaCoreSubMap β hβ (altConjIcoMeasurableEquiv β z) :=
  Subtype.ext <| by
    change altConjMap β (greedyAltDomainEquiv p (altBetaIcoMap β z)) =
      lazyAltBetaMap β (altConjMap β (greedyAltDomainEquiv p z))
    rw [greedyAltDomainEquiv_altBetaIcoMap]
    exact altConjMap_comp_altBetaMap hβ (greedyAltDomainEquiv p z).2
/-- **Isomorphism between the extended greedy and extended lazy $\boldsymbol{\beta}$-systems**. -/
theorem isomorphism_greedy_lazy {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsMeasurablyIsomorphic (extAltBetaSubMap β hβ) (extAltInvMeasure β hβ)
      (lazyAltBetaSubMap β hβ) (lazyAltInvMeasure β hβ) :=
  (transport_along_equiv (altConjMeasurableEquiv β) (altConjMeasurableEquiv_extAltBetaSubMap hβ)
    (measurable_lazyAltBetaSubMap β hβ) (global_theorem_alternateBase_extended hβ)).1
/-- **Global theorem for the lazy $\boldsymbol{\beta}$-transformation on
$\mathcal{L}_{\boldsymbol{\beta}}$**: unique $L_{\boldsymbol{\beta}}$-invariant AC probability
measure, equivalence with $\lambda_p \circ \phi_{\boldsymbol{\beta}}^{-1}$, ergodicity, and entropy
$\frac{1}{p} \log(\beta_{p-1} \cdots \beta_0)$. -/
theorem global_theorem_lazy_extended {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsProbabilityMeasure (lazyAltInvMeasure β hβ) ∧
      MeasurePreserving (lazyAltBetaSubMap β hβ) (lazyAltInvMeasure β hβ) (lazyAltInvMeasure β hβ) ∧
      (lazyAltInvMeasure β hβ ≪ lazyAltLebMeasure β hβ ∧
        lazyAltLebMeasure β hβ ≪ lazyAltInvMeasure β hβ) ∧
      Ergodic (lazyAltBetaSubMap β hβ) (lazyAltInvMeasure β hβ) ∧
      (∀ ρ : Measure (lazyAltDomain β), IsProbabilityMeasure ρ →
        ρ ≪ lazyAltLebMeasure β hβ → MeasurePreserving (lazyAltBetaSubMap β hβ) ρ ρ →
          ρ = lazyAltInvMeasure β hβ) ∧
      kolmogorovSinaiEntropy (lazyAltBetaSubMap β hβ) (lazyAltInvMeasure β hβ) =
        ENNReal.ofReal ((p : ℝ)⁻¹ * Real.log (∏ i : Fin p, β i)) :=
  (transport_along_equiv (altConjMeasurableEquiv β) (altConjMeasurableEquiv_extAltBetaSubMap hβ)
    (measurable_lazyAltBetaSubMap β hβ) (global_theorem_alternateBase_extended hβ)).2
/-- **Isomorphism between the core greedy and core lazy $\boldsymbol{\beta}$-systems**. -/
theorem isomorphism_greedy_lazy_core {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsMeasurablyIsomorphic (altBetaIcoMap β) (altInvMeasure β hβ)
      (lazyAltBetaCoreSubMap β hβ) (lazyAltCoreInvMeasure β hβ) :=
  (transport_along_equiv (altConjIcoMeasurableEquiv β) (altConjIcoMeasurableEquiv_altBetaIcoMap hβ)
    (measurable_lazyAltBetaCoreSubMap β hβ) (global_theorem_alternateBase hβ)).1
/-- **Global theorem for the restricted lazy $\boldsymbol{\beta}$-transformation on
$\mathcal{L}_{\boldsymbol{\beta}}'$**: unique $L_{\boldsymbol{\beta}}$-invariant AC probability
measure, equivalence with $\lambda_p \circ \phi_{\boldsymbol{\beta}}^{-1}$, ergodicity, and entropy
$\frac{1}{p} \log(\beta_{p-1} \cdots \beta_0)$. -/
theorem global_theorem_lazy_core {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsProbabilityMeasure (lazyAltCoreInvMeasure β hβ) ∧
      MeasurePreserving (lazyAltBetaCoreSubMap β hβ)
        (lazyAltCoreInvMeasure β hβ) (lazyAltCoreInvMeasure β hβ) ∧
      (lazyAltCoreInvMeasure β hβ ≪ lazyAltCoreLebMeasure β ∧
        lazyAltCoreLebMeasure β ≪ lazyAltCoreInvMeasure β hβ) ∧
      Ergodic (lazyAltBetaCoreSubMap β hβ) (lazyAltCoreInvMeasure β hβ) ∧
      (∀ ρ : Measure (lazyAltCoreDomain β), IsProbabilityMeasure ρ →
        ρ ≪ lazyAltCoreLebMeasure β → MeasurePreserving (lazyAltBetaCoreSubMap β hβ) ρ ρ →
          ρ = lazyAltCoreInvMeasure β hβ) ∧
      kolmogorovSinaiEntropy (lazyAltBetaCoreSubMap β hβ) (lazyAltCoreInvMeasure β hβ) =
        ENNReal.ofReal ((p : ℝ)⁻¹ * Real.log (∏ i : Fin p, β i)) :=
  (transport_along_equiv (altConjIcoMeasurableEquiv β) (altConjIcoMeasurableEquiv_altBetaIcoMap hβ)
    (measurable_lazyAltBetaCoreSubMap β hβ) (global_theorem_alternateBase hβ)).2
end GreedyLazyIsomorphisms

/-! ### 3. Alternate-base $\boldsymbol{\beta}$-shift, real-base $\beta$-shift, and lazy shift
(Section 6) -/
section ShiftIsomorphisms
variable {p : ℕ} [NeZero p]
/-- Subtype skew-shift map $\sigma_p$ on `altShiftDomain β hβ`. -/
def altShiftSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : altShiftDomain β hβ) : altShiftDomain β hβ :=
  ⟨altShiftMap z.1, mapsTo_altShiftMap_altShiftDomain hβ z.2⟩
lemma altShiftSubMap_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : altShiftDomain β hβ) :
    (altShiftSubMap β hβ z : Fin p × (ℕ → Fin (maxCeil β))) = altShiftMap z.1 := rfl
@[simp] lemma coe_altShiftSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : altShiftDomain β hβ) :
    (altShiftSubMap β hβ z : Fin p × (ℕ → Fin (maxCeil β))) = altShiftMap z.1 := rfl
lemma measurable_altShiftSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measurable (altShiftSubMap β hβ) :=
  (measurable_altShiftMap.comp measurable_subtype_coe).subtype_mk
/-- Coding map $\psi_{\boldsymbol{\beta}} : [\![0, p - 1]\!] \times [0, 1) \to
\bigcup_{i=0}^{p-1} (\{i\} \times S_{\boldsymbol{\beta}^{(i)}})$. -/
noncomputable def altCodingSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × Ico (0 : ℝ) 1) : altShiftDomain β hβ :=
  ⟨altCodingMap β hβ (greedyAltDomainEquiv p z).1,
    mapsTo_altCodingMap β hβ (greedyAltDomainEquiv p z).2⟩
lemma altCodingSubMap_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : Fin p × Ico (0 : ℝ) 1) :
    (altCodingSubMap β hβ z : Fin p × (ℕ → Fin (maxCeil β))) =
      altCodingMap β hβ (z.1, z.2.1) := rfl
@[simp] lemma coe_altCodingSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × Ico (0 : ℝ) 1) :
    (altCodingSubMap β hβ z : Fin p × (ℕ → Fin (maxCeil β))) =
      altCodingMap β hβ (z.1, z.2.1) := rfl
lemma measurable_altCodingSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measurable (altCodingSubMap β hβ) :=
  ((measurable_altCodingMap β hβ).comp
    (measurable_subtype_coe.comp (greedyAltDomainEquiv p).measurable)).subtype_mk
/-- Measurable left-inverse decoding map from `altShiftDomain β hβ` to
`Fin p × Set.Ico (0 : ℝ) 1`. -/
noncomputable def altDecodeSubMap (β : Fin p → ℝ) {hβ : ∀ i, 1 < β i}
    (w : altShiftDomain β hβ) : Fin p × Ico (0 : ℝ) 1 :=
  ((altDecodeMap β w.1).1, ⟨(Ico (0 : ℝ) 1).indicator id (altDecodeMap β w.1).2,
    (Classical.em ((altDecodeMap β w.1).2 ∈ Ico (0 : ℝ) 1)).elim
      (fun hy ↦ (indicator_of_mem hy id).symm ▸ hy)
      (fun hy ↦ (indicator_of_notMem hy id).symm ▸ ⟨le_rfl, zero_lt_one⟩)⟩)
lemma altDecodeSubMap_def (β : Fin p → ℝ) {hβ : ∀ i, 1 < β i} (w : altShiftDomain β hβ) :
    (altDecodeSubMap β w).1 = (altDecodeMap β w.1).1 ∧
      ((altDecodeSubMap β w).2 : ℝ) = (Ico (0 : ℝ) 1).indicator id (altDecodeMap β w.1).2 :=
  ⟨rfl, rfl⟩
lemma measurable_altDecodeSubMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    Measurable (altDecodeSubMap β (hβ := hβ)) := by
  have hd : Measurable fun w : altShiftDomain β hβ ↦ altDecodeMap β w.1 :=
    (measurable_altDecodeMap hβ).comp measurable_subtype_coe
  exact (measurable_fst.comp hd).prodMk
    (((measurable_id.indicator measurableSet_Ico).comp (measurable_snd.comp hd)).subtype_mk)
@[simp] lemma altDecodeSubMap_altCodingSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × Ico (0 : ℝ) 1) : altDecodeSubMap β (altCodingSubMap β hβ z) = z := by
  have hd : altDecodeMap β (altCodingMap β hβ (z.1, z.2.1)) = (z.1, z.2.1) :=
    altDecodeMap_comp_altCodingMap hβ (greedyAltDomainEquiv p z).2
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [(altDecodeSubMap_def β _).1, coe_altCodingSubMap, hd]
  · rw [(altDecodeSubMap_def β _).2, coe_altCodingSubMap, hd, indicator_of_mem z.2.2 id, id_eq]
/-- `altCodingSubMap β hβ` is injective on `Fin p × Set.Ico (0 : ℝ) 1`. -/
theorem injective_altCodingSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Injective (altCodingSubMap β hβ) :=
  LeftInverse.injective (altDecodeSubMap_altCodingSubMap β hβ)
/-- Pointwise intertwining $\psi_{\boldsymbol{\beta}} \circ T_{\boldsymbol{\beta}} =
\sigma_p \circ \psi_{\boldsymbol{\beta}}$. -/
theorem altCodingSubMap_altBetaIcoMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × Ico (0 : ℝ) 1) :
    altCodingSubMap β hβ (altBetaIcoMap β z) = altShiftSubMap β hβ (altCodingSubMap β hβ z) :=
  Subtype.ext <| by
    change altCodingMap β hβ (greedyAltDomainEquiv p (altBetaIcoMap β z)) =
      altShiftMap (altCodingMap β hβ (greedyAltDomainEquiv p z))
    rw [greedyAltDomainEquiv_altBetaIcoMap]
    exact altCodingMap_comp_altBetaMap β hβ (greedyAltDomainEquiv p z).2
/-- The $\sigma_p$-invariant Parry-type shift measure $\rho_{\boldsymbol{\beta}} :=
\mu_{\boldsymbol{\beta}} \circ \psi_{\boldsymbol{\beta}}^{-1}$ on `altShiftDomain β hβ`. -/
noncomputable def altShiftInvMeasure (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measure (altShiftDomain β hβ) := (altInvMeasure β hβ).map (altCodingSubMap β hβ)
lemma altShiftInvMeasure_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    altShiftInvMeasure β hβ = (altInvMeasure β hβ).map (altCodingSubMap β hβ) := rfl
/-- Pushforward reference measure $\lambda_p \circ \psi_{\boldsymbol{\beta}}^{-1}$ on
`altShiftDomain β hβ`. -/
noncomputable def altShiftLebMeasure (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measure (altShiftDomain β hβ) := (altLebMeasure p).map (altCodingSubMap β hβ)
lemma altShiftLebMeasure_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    altShiftLebMeasure β hβ = (altLebMeasure p).map (altCodingSubMap β hβ) := rfl
/-- **Alternate-base $\boldsymbol{\beta}$-shift isomorphism**: $\psi_{\boldsymbol{\beta}}$ defines
a measurable dynamical isomorphism between `(altBetaIcoMap β, altInvMeasure β hβ)` and
`(altShiftSubMap β hβ, altShiftInvMeasure β hβ)`. -/
theorem isomorphism_greedy_shift {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsMeasurablyIsomorphic (altBetaIcoMap β) (altInvMeasure β hβ)
      (altShiftSubMap β hβ) (altShiftInvMeasure β hβ) :=
  (transport_along_leftInverse (measurable_altCodingSubMap β hβ) (measurable_altDecodeSubMap hβ)
    (altDecodeSubMap_altCodingSubMap β hβ) (altCodingSubMap_altBetaIcoMap β hβ)
    (measurable_altShiftSubMap β hβ) (global_theorem_alternateBase hβ)).1
/-- **Global theorem for the alternate-base $\boldsymbol{\beta}$-shift**:
$\rho_{\boldsymbol{\beta}}$ is the unique $\sigma_p$-invariant probability measure on
$\mathcal{G}_{\boldsymbol{\beta}}$ absolutely continuous with respect to
$\lambda_p \circ \psi_{\boldsymbol{\beta}}^{-1}$, equivalent to it, ergodic, with entropy
$\frac{1}{p} \log(\beta_{p-1} \cdots \beta_0)$. -/
theorem global_theorem_altShift {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsProbabilityMeasure (altShiftInvMeasure β hβ) ∧
      MeasurePreserving (altShiftSubMap β hβ) (altShiftInvMeasure β hβ) (altShiftInvMeasure β hβ) ∧
      (altShiftInvMeasure β hβ ≪ altShiftLebMeasure β hβ ∧
        altShiftLebMeasure β hβ ≪ altShiftInvMeasure β hβ) ∧
      Ergodic (altShiftSubMap β hβ) (altShiftInvMeasure β hβ) ∧
      (∀ ρ : Measure (altShiftDomain β hβ), IsProbabilityMeasure ρ →
        ρ ≪ altShiftLebMeasure β hβ → MeasurePreserving (altShiftSubMap β hβ) ρ ρ →
          ρ = altShiftInvMeasure β hβ) ∧
      kolmogorovSinaiEntropy (altShiftSubMap β hβ) (altShiftInvMeasure β hβ) =
        ENNReal.ofReal ((p : ℝ)⁻¹ * Real.log (∏ i : Fin p, β i)) :=
  (transport_along_leftInverse (measurable_altCodingSubMap β hβ) (measurable_altDecodeSubMap hβ)
    (altDecodeSubMap_altCodingSubMap β hβ) (altCodingSubMap_altBetaIcoMap β hβ)
    (measurable_altShiftSubMap β hβ) (global_theorem_alternateBase hβ)).2

/-! #### Specialization to the real-base ($p = 1$) $\beta$-shift -/
section RealBaseShiftSpecialization
private def wordFinCastHomeomorph {M N : ℕ} (h : M = N) : (ℕ → Fin M) ≃ₜ (ℕ → Fin N) where
  toFun w n := Fin.cast h (w n)
  invFun w n := Fin.cast h.symm (w n)
  left_inv w := funext fun n ↦ by simp
  right_inv w := funext fun n ↦ by simp
  continuous_toFun := continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := Fin.cast h)).comp (continuous_apply n)
  continuous_invFun := continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := Fin.cast h.symm)).comp (continuous_apply n)
private lemma maxCeil_const_finOne (b : ℝ) : maxCeil (fun _ : Fin 1 ↦ b) = Nat.ceil b := by
  simp [maxCeil_def]
/-- Greedy $\beta$-expansion word $d_\beta(x) \in \mathbb{N} \to \mathrm{Fin}\,\lceil\beta\rceil$
for a real base $b > 1$. -/
noncomputable def realBetaWord (b : ℝ) (hb : 1 < b) (x : ℝ) : ℕ → Fin (Nat.ceil b) :=
  fun n ↦ Fin.cast (by simp [maxCeil_def])
    (greedyAltWordShift (fun _ : Fin 1 ↦ b) (fun _ ↦ hb) 0 x n)
lemma realBetaWord_def (b : ℝ) (hb : 1 < b) (x : ℝ) (n : ℕ) :
    realBetaWord b hb x n = Fin.cast (by simp [maxCeil_def])
      (greedyAltWordShift (fun _ : Fin 1 ↦ b) (fun _ ↦ hb) 0 x n) := rfl
@[simp] lemma realBetaWord_val (b : ℝ) (hb : 1 < b) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (realBetaWord b hb x n).1 = greedyDigit (fun _ ↦ b) x n := by
  have hcb : cyclicBase (shiftBase (fun _ : Fin 1 ↦ b) 0) = fun _ ↦ b :=
    funext fun _ ↦ by simp [cyclicBase_def]
  rw [realBetaWord_def, Fin.val_cast,
    greedyAltWordShift_val (β := fun _ : Fin 1 ↦ b) (fun _ ↦ hb) 0 hx n, hcb]
/-- Set $D_\beta = \{d_\beta(x) \mid x \in [0, 1)\}$ of greedy $\beta$-expansions on $[0, 1)$. -/
noncomputable def realBetaExpSet (b : ℝ) (hb : 1 < b) : Set (ℕ → Fin (Nat.ceil b)) :=
  realBetaWord b hb '' Ico 0 1
lemma realBetaExpSet_def (b : ℝ) (hb : 1 < b) :
    realBetaExpSet b hb = realBetaWord b hb '' Ico 0 1 := rfl
/-- The real-base $\beta$-shift $S_\beta = \overline{D_\beta}$ over `Fin (Nat.ceil b)`. -/
noncomputable def realBetaShiftSet (b : ℝ) (hb : 1 < b) : Set (ℕ → Fin (Nat.ceil b)) :=
  closure (realBetaExpSet b hb)
lemma realBetaShiftSet_def (b : ℝ) (hb : 1 < b) :
    realBetaShiftSet b hb = closure (realBetaExpSet b hb) := rfl
private lemma realBetaShiftSet_eq_image (b : ℝ) (hb : 1 < b) :
    realBetaShiftSet b hb = wordFinCastHomeomorph (maxCeil_const_finOne b) ''
      altShiftSetShift (fun _ : Fin 1 ↦ b) (fun _ ↦ hb) 0 := by
  have himg : realBetaWord b hb '' Ico 0 1 = wordFinCastHomeomorph (maxCeil_const_finOne b) ''
      (greedyAltWordShift (fun _ : Fin 1 ↦ b) (fun _ ↦ hb) 0 '' Ico 0 1) := by
    rw [image_image]; rfl
  rw [realBetaShiftSet_def, realBetaExpSet_def, himg, altShiftSetShift_def,
    greedyAltExpSetShift_def, ← Homeomorph.image_closure]
lemma mapsTo_wordShift_realBetaShiftSet (b : ℝ) (hb : 1 < b) :
    MapsTo wordShift (realBetaShiftSet b hb) (realBetaShiftSet b hb) := by
  rw [realBetaShiftSet_eq_image]; rintro _ ⟨u, hu, rfl⟩
  have h1 := wordShift_mem_altShiftSetShift_succ (β := fun _ : Fin 1 ↦ b) (fun _ ↦ hb) 0 hu
  rw [← altShiftSetShift_mod _ _ 1, Nat.mod_one] at h1; exact ⟨wordShift u, h1, rfl⟩
/-- Restricted left-shift operator $\sigma|_{S_\beta}$ on `realBetaShiftSet b hb`. -/
def realBetaShiftSubMap (b : ℝ) (hb : 1 < b)
    (w : realBetaShiftSet b hb) : realBetaShiftSet b hb :=
  ⟨wordShift w.1, mapsTo_wordShift_realBetaShiftSet b hb w.2⟩
lemma realBetaShiftSubMap_def (b : ℝ) (hb : 1 < b) (w : realBetaShiftSet b hb) :
    (realBetaShiftSubMap b hb w : ℕ → Fin (Nat.ceil b)) = wordShift w.1 := rfl
@[simp] lemma coe_realBetaShiftSubMap (b : ℝ) (hb : 1 < b) (w : realBetaShiftSet b hb) :
    (realBetaShiftSubMap b hb w : ℕ → Fin (Nat.ceil b)) = wordShift w.1 := rfl
lemma measurable_realBetaShiftSubMap (b : ℝ) (hb : 1 < b) :
    Measurable (realBetaShiftSubMap b hb) :=
  (measurable_wordShift.comp measurable_subtype_coe).subtype_mk
/-- Real-base coding map $\psi_\beta : [0, 1) \to S_\beta$, $x \mapsto d_\beta(x)$. -/
noncomputable def realBetaCodingSubMap (b : ℝ) (hb : 1 < b)
    (x : Ico (0 : ℝ) 1) : realBetaShiftSet b hb :=
  ⟨realBetaWord b hb x.1, subset_closure ⟨x.1, x.2, rfl⟩⟩
lemma realBetaCodingSubMap_def (b : ℝ) (hb : 1 < b) (x : Ico (0 : ℝ) 1) :
    (realBetaCodingSubMap b hb x : ℕ → Fin (Nat.ceil b)) = realBetaWord b hb x.1 := rfl
@[simp] lemma coe_realBetaCodingSubMap (b : ℝ) (hb : 1 < b) (x : Ico (0 : ℝ) 1) :
    (realBetaCodingSubMap b hb x : ℕ → Fin (Nat.ceil b)) = realBetaWord b hb x.1 := rfl
lemma measurable_realBetaCodingSubMap (b : ℝ) (hb : 1 < b) :
    Measurable (realBetaCodingSubMap b hb) := by
  have hm_word : Measurable fun x : Ico (0 : ℝ) 1 ↦ realBetaWord b hb x.1 := by
    have heq : (fun x : Ico (0 : ℝ) 1 ↦ realBetaWord b hb x.1) =
        wordFinCastHomeomorph (maxCeil_const_finOne b) ∘ Prod.snd ∘
          altCodingMap (fun _ : Fin 1 ↦ b) (fun _ ↦ hb) ∘ fun x ↦ ((0 : Fin 1), x.1) := by
      ext x n; rfl
    rw [heq]
    exact (wordFinCastHomeomorph _).continuous.measurable.comp
      (measurable_snd.comp ((measurable_altCodingMap _ _).comp
        (measurable_const.prodMk measurable_subtype_coe)))
  exact hm_word.subtype_mk
private noncomputable def realBetaDecodeSubMap (b : ℝ) {hb : 1 < b}
    (w : realBetaShiftSet b hb) : Ico (0 : ℝ) 1 :=
  let u := (altDecodeMap (fun _ : Fin 1 ↦ b)
    (0, (wordFinCastHomeomorph (maxCeil_const_finOne b)).symm w.1)).2
  ⟨(Ico (0 : ℝ) 1).indicator id u, (Classical.em (u ∈ Ico (0 : ℝ) 1)).elim
    (fun hy ↦ (indicator_of_mem hy id).symm ▸ hy)
    (fun hy ↦ (indicator_of_notMem hy id).symm ▸ ⟨le_rfl, zero_lt_one⟩)⟩
private lemma measurable_realBetaDecodeSubMap {b : ℝ} (hb : 1 < b) :
    Measurable (realBetaDecodeSubMap b (hb := hb)) := by
  have hu : Measurable fun w : realBetaShiftSet b hb ↦
      (altDecodeMap (fun _ : Fin 1 ↦ b)
        (0, (wordFinCastHomeomorph (maxCeil_const_finOne b)).symm w.1)).2 :=
    measurable_snd.comp ((measurable_altDecodeMap (p := 1) (fun _ ↦ hb)).comp
      (measurable_const.prodMk
        ((wordFinCastHomeomorph _).symm.continuous.measurable.comp measurable_subtype_coe)))
  exact ((measurable_id.indicator measurableSet_Ico).comp hu).subtype_mk
private lemma realBetaDecodeSubMap_leftInverse (b : ℝ) (hb : 1 < b) (x : Ico (0 : ℝ) 1) :
    realBetaDecodeSubMap b (realBetaCodingSubMap b hb x) = x := by
  have hd := congrArg Prod.snd <| altDecodeMap_comp_altCodingMap (β := fun _ : Fin 1 ↦ b)
    (fun _ ↦ hb) (mem_greedyAltDomain_iff.mpr x.2 : ((0 : Fin 1), x.1) ∈ greedyAltDomain 1)
  have hcast : (wordFinCastHomeomorph (maxCeil_const_finOne b)).symm (realBetaWord b hb x.1) =
      greedyAltWordShift (fun _ : Fin 1 ↦ b) (fun _ ↦ hb) 0 x.1 := by ext n; rfl
  apply Subtype.ext
  change (Ico (0 : ℝ) 1).indicator id
    (altDecodeMap (fun _ : Fin 1 ↦ b)
      (0, (wordFinCastHomeomorph (maxCeil_const_finOne b)).symm (realBetaWord b hb x.1))).2 = x.1
  rw [altCodingMap_apply, Fin.val_zero] at hd
  rw [hcast, hd, indicator_of_mem x.2 id, id_eq]
lemma realBetaCodingSubMap_betaMap (b : ℝ) (hb : 1 < b) (x : Ico (0 : ℝ) 1) :
    realBetaCodingSubMap b hb (restrictIcoMap (betaMap b) x) =
      realBetaShiftSubMap b hb (realBetaCodingSubMap b hb x) := by
  apply Subtype.ext; ext n
  have hc := congrArg Prod.snd <| altCodingMap_comp_altBetaMap (fun _ : Fin 1 ↦ b) (fun _ ↦ hb)
    (mem_greedyAltDomain_iff.mpr x.2 : ((0 : Fin 1), x.1) ∈ greedyAltDomain 1)
  rw [altBetaMap_apply, altCodingMap_apply, altShiftMap_apply, altCodingMap_apply] at hc
  have h10 : ((0 : Fin 1) + 1).1 = 0 := Subsingleton.elim ((0 : Fin 1) + 1) 0 ▸ rfl
  dsimp only at hc; rw [h10, Fin.val_zero] at hc
  rw [coe_realBetaCodingSubMap, coe_realBetaShiftSubMap, coe_realBetaCodingSubMap,
    coe_restrictIcoMap_of_mem (betaMap_mem_Ico _ _), wordShift_apply,
    realBetaWord_def, realBetaWord_def, congrFun hc n, wordShift_apply]
/-- Shift-invariant measure $\mu_\beta \circ \psi_\beta^{-1}$ on `realBetaShiftSet b hb`. -/
noncomputable def realBetaShiftInvMeasure (b : ℝ) (hb : 1 < b) : Measure (realBetaShiftSet b hb) :=
  (realBetaMeasure b hb).map (realBetaCodingSubMap b hb)
lemma realBetaShiftInvMeasure_def (b : ℝ) (hb : 1 < b) :
    realBetaShiftInvMeasure b hb = (realBetaMeasure b hb).map (realBetaCodingSubMap b hb) := rfl
/-- Pushforward Lebesgue reference measure $\lambda \circ \psi_\beta^{-1}$ on
`realBetaShiftSet b hb`. -/
noncomputable def realBetaShiftLebMeasure (b : ℝ) (hb : 1 < b) : Measure (realBetaShiftSet b hb) :=
  (restrictIcoMeasure (volume : Measure ℝ)).map (realBetaCodingSubMap b hb)
lemma realBetaShiftLebMeasure_def (b : ℝ) (hb : 1 < b) :
    realBetaShiftLebMeasure b hb =
      (restrictIcoMeasure (volume : Measure ℝ)).map (realBetaCodingSubMap b hb) := rfl
private lemma realBeta_base_pkg {b : ℝ} (hb : 1 < b) :
    sysPkg (restrictIcoMap (betaMap b)) (realBetaMeasure b hb)
      (restrictIcoMeasure (volume : Measure ℝ)) (ENNReal.ofReal (Real.log b)) :=
  ⟨isProbabilityMeasure_realBetaMeasure hb, measurePreserving_realBetaMeasure hb,
   realBetaMeasure_equiv_leb hb, ergodic_realBetaMeasure hb,
   fun _ hp hac hm ↦ @eq_realBetaMeasure_of_ac b hb _ hp hac hm,
   kolmogorovSinaiEntropy_realBetaMeasure hb⟩
/-- **Real-base $\beta$-shift isomorphism**: for every $b > 1$, $\psi_b(x) = d_b(x)$ defines a
measurable dynamical isomorphism from `([0, 1), realBetaMeasure b hb, restrictIcoMap (betaMap b))`
to `(realBetaShiftSet b hb, realBetaShiftInvMeasure b hb, realBetaShiftSubMap b hb)`. -/
theorem isomorphism_realBeta_shift {b : ℝ} (hb : 1 < b) :
    IsMeasurablyIsomorphic (restrictIcoMap (betaMap b)) (realBetaMeasure b hb)
      (realBetaShiftSubMap b hb) (realBetaShiftInvMeasure b hb) :=
  (transport_along_leftInverse (measurable_realBetaCodingSubMap b hb)
    (measurable_realBetaDecodeSubMap hb) (realBetaDecodeSubMap_leftInverse b hb)
    (realBetaCodingSubMap_betaMap b hb) (measurable_realBetaShiftSubMap b hb)
    (realBeta_base_pkg hb)).1
/-- **Global theorem for the real-base $\beta$-shift**: `realBetaShiftInvMeasure b hb` is the
unique $\sigma|_{S_b}$-invariant probability measure absolutely continuous with respect to
`realBetaShiftLebMeasure b hb`, equivalent to it, ergodic, with entropy $\log b$. -/
theorem global_theorem_realBetaShift {b : ℝ} (hb : 1 < b) :
    IsProbabilityMeasure (realBetaShiftInvMeasure b hb) ∧
      MeasurePreserving (realBetaShiftSubMap b hb)
        (realBetaShiftInvMeasure b hb) (realBetaShiftInvMeasure b hb) ∧
      (realBetaShiftInvMeasure b hb ≪ realBetaShiftLebMeasure b hb ∧
        realBetaShiftLebMeasure b hb ≪ realBetaShiftInvMeasure b hb) ∧
      Ergodic (realBetaShiftSubMap b hb) (realBetaShiftInvMeasure b hb) ∧
      (∀ ρ : Measure (realBetaShiftSet b hb), IsProbabilityMeasure ρ →
        ρ ≪ realBetaShiftLebMeasure b hb → MeasurePreserving (realBetaShiftSubMap b hb) ρ ρ →
          ρ = realBetaShiftInvMeasure b hb) ∧
      kolmogorovSinaiEntropy (realBetaShiftSubMap b hb) (realBetaShiftInvMeasure b hb) =
        ENNReal.ofReal (Real.log b) :=
  (transport_along_leftInverse (measurable_realBetaCodingSubMap b hb)
    (measurable_realBetaDecodeSubMap hb) (realBetaDecodeSubMap_leftInverse b hb)
    (realBetaCodingSubMap_betaMap b hb) (measurable_realBetaShiftSubMap b hb)
    (realBeta_base_pkg hb)).2
end RealBaseShiftSpecialization

/-! #### Lazy $\boldsymbol{\beta}$-shift isomorphism and composite lazy coding map -/
/-- Subtype skew-shift map $\sigma_p'$ on `lazyAltShiftDomain β hβ`. -/
def lazyAltShiftSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : lazyAltShiftDomain β hβ) : lazyAltShiftDomain β hβ :=
  ⟨altShiftMap z.1, mapsTo_altShiftMap_lazyAltShiftDomain hβ z.2⟩
lemma lazyAltShiftSubMap_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : lazyAltShiftDomain β hβ) :
    (lazyAltShiftSubMap β hβ z : Fin p × (ℕ → Fin (maxCeil β))) = altShiftMap z.1 := rfl
@[simp] lemma coe_lazyAltShiftSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : lazyAltShiftDomain β hβ) :
    (lazyAltShiftSubMap β hβ z : Fin p × (ℕ → Fin (maxCeil β))) = altShiftMap z.1 := rfl
lemma measurable_lazyAltShiftSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measurable (lazyAltShiftSubMap β hβ) :=
  (measurable_altShiftMap.comp measurable_subtype_coe).subtype_mk
/-- Invariant probability measure $\rho_{\boldsymbol{\beta}} \circ \theta_{\boldsymbol{\beta}}^{-1}$
on `lazyAltShiftDomain β hβ` ($\mathcal{G}_{\boldsymbol{\beta}}'$). -/
noncomputable def lazyAltShiftInvMeasure (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measure (lazyAltShiftDomain β hβ) :=
  (altShiftInvMeasure β hβ).map (altShiftReflectMeasurableEquiv β hβ)
lemma lazyAltShiftInvMeasure_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    lazyAltShiftInvMeasure β hβ =
      (altShiftInvMeasure β hβ).map (altShiftReflectMeasurableEquiv β hβ) := rfl
/-- Pushforward reference measure $\lambda_p \circ \psi_{\boldsymbol{\beta}}^{-1} \circ
\theta_{\boldsymbol{\beta}}^{-1}$ on `lazyAltShiftDomain β hβ`. -/
noncomputable def lazyAltShiftLebMeasure (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measure (lazyAltShiftDomain β hβ) :=
  (altShiftLebMeasure β hβ).map (altShiftReflectMeasurableEquiv β hβ)
lemma lazyAltShiftLebMeasure_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    lazyAltShiftLebMeasure β hβ =
      (altShiftLebMeasure β hβ).map (altShiftReflectMeasurableEquiv β hβ) := rfl
/-- Exact conjugacy $\theta_{\boldsymbol{\beta}} \circ \sigma_p =
\sigma_p' \circ \theta_{\boldsymbol{\beta}}$. -/
theorem altShiftReflectMeasurableEquiv_altShiftSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : altShiftDomain β hβ) : altShiftReflectMeasurableEquiv β hβ (altShiftSubMap β hβ z) =
      lazyAltShiftSubMap β hβ (altShiftReflectMeasurableEquiv β hβ z) :=
  Subtype.ext (altShiftReflect_comp_altShiftMap β hβ z.1)
/-- **Isomorphism between the greedy $\boldsymbol{\beta}$-shift and the lazy
$\boldsymbol{\beta}$-shift**: $\theta_{\boldsymbol{\beta}}$ defines a measurable dynamical
isomorphism between `(altShiftSubMap β hβ, altShiftInvMeasure β hβ)` and
`(lazyAltShiftSubMap β hβ, lazyAltShiftInvMeasure β hβ)`. -/
theorem isomorphism_greedyShift_lazyShift {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsMeasurablyIsomorphic (altShiftSubMap β hβ) (altShiftInvMeasure β hβ)
      (lazyAltShiftSubMap β hβ) (lazyAltShiftInvMeasure β hβ) :=
  (transport_along_equiv (altShiftReflectMeasurableEquiv β hβ)
    (altShiftReflectMeasurableEquiv_altShiftSubMap β hβ) (measurable_lazyAltShiftSubMap β hβ)
    (global_theorem_altShift hβ)).1
/-- **Global theorem for the lazy $\boldsymbol{\beta}$-shift**:
`lazyAltShiftInvMeasure β hβ` is the unique $\sigma_p'$-invariant probability measure on
$\mathcal{G}_{\boldsymbol{\beta}}'$ absolutely continuous with respect to
`lazyAltShiftLebMeasure β hβ`, equivalent to it, ergodic, with entropy
$\frac{1}{p} \log(\beta_{p-1} \cdots \beta_0)$. -/
theorem global_theorem_lazyAltShift {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsProbabilityMeasure (lazyAltShiftInvMeasure β hβ) ∧
      MeasurePreserving (lazyAltShiftSubMap β hβ)
        (lazyAltShiftInvMeasure β hβ) (lazyAltShiftInvMeasure β hβ) ∧
      (lazyAltShiftInvMeasure β hβ ≪ lazyAltShiftLebMeasure β hβ ∧
        lazyAltShiftLebMeasure β hβ ≪ lazyAltShiftInvMeasure β hβ) ∧
      Ergodic (lazyAltShiftSubMap β hβ) (lazyAltShiftInvMeasure β hβ) ∧
      (∀ ρ : Measure (lazyAltShiftDomain β hβ), IsProbabilityMeasure ρ →
        ρ ≪ lazyAltShiftLebMeasure β hβ → MeasurePreserving (lazyAltShiftSubMap β hβ) ρ ρ →
          ρ = lazyAltShiftInvMeasure β hβ) ∧
      kolmogorovSinaiEntropy (lazyAltShiftSubMap β hβ) (lazyAltShiftInvMeasure β hβ) =
        ENNReal.ofReal ((p : ℝ)⁻¹ * Real.log (∏ i : Fin p, β i)) :=
  (transport_along_equiv (altShiftReflectMeasurableEquiv β hβ)
    (altShiftReflectMeasurableEquiv_altShiftSubMap β hβ) (measurable_lazyAltShiftSubMap β hβ)
    (global_theorem_altShift hβ)).2
/-- Composite lazy coding map $\theta_{\boldsymbol{\beta}} \circ \psi_{\boldsymbol{\beta}} \circ
\phi_{\boldsymbol{\beta}}^{-1}$ from `lazyAltCoreDomain β` to `lazyAltShiftDomain β hβ`. -/
noncomputable def lazyAltCodingSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : lazyAltCoreDomain β) : lazyAltShiftDomain β hβ :=
  altShiftReflectMeasurableEquiv β hβ
    (altCodingSubMap β hβ ((altConjIcoMeasurableEquiv β).symm z))
lemma lazyAltCodingSubMap_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : lazyAltCoreDomain β) :
    lazyAltCodingSubMap β hβ z = altShiftReflectMeasurableEquiv β hβ
      (altCodingSubMap β hβ ((altConjIcoMeasurableEquiv β).symm z)) := rfl
/-- Pointwise evaluation confirming $(\theta_{\boldsymbol{\beta}} \circ \psi_{\boldsymbol{\beta}}
\circ \phi_{\boldsymbol{\beta}}^{-1})(i, x) = (i, \ell_{\boldsymbol{\beta}^{(i)}}(x))$ on
`lazyAltCoreDomain β`. -/
@[simp] theorem coe_lazyAltCodingSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : lazyAltCoreDomain β) :
    (lazyAltCodingSubMap β hβ z : Fin p × (ℕ → Fin (maxCeil β))) =
      (z.1.1, lazyAltWordShift β hβ z.1.1.1 z.1.2) := by
  rw [lazyAltCodingSubMap_def, altShiftReflectMeasurableEquiv_apply, coe_altCodingSubMap]
  have hsymm : (((altConjIcoMeasurableEquiv β).symm z).1,
      (((altConjIcoMeasurableEquiv β).symm z).2 : ℝ)) = altConjMap β z.1 := Prod.ext rfl rfl
  rw [hsymm]; exact altShiftReflect_comp_altCodingMap_comp_altConjMap β hβ z.2
lemma measurable_lazyAltCodingSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measurable (lazyAltCodingSubMap β hβ) :=
  (altShiftReflectMeasurableEquiv β hβ).measurable.comp
    ((measurable_altCodingSubMap β hβ).comp (altConjIcoMeasurableEquiv β).symm.measurable)
/-- `lazyAltCodingSubMap β hβ` is injective on `lazyAltCoreDomain β`. -/
theorem injective_lazyAltCodingSubMap (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Injective (lazyAltCodingSubMap β hβ) :=
  (altShiftReflectMeasurableEquiv β hβ).injective.comp
    ((injective_altCodingSubMap β hβ).comp (altConjIcoMeasurableEquiv β).symm.injective)
/-- `lazyAltCodingSubMap β hβ` pushes `lazyAltCoreInvMeasure β hβ` forward to
`lazyAltShiftInvMeasure β hβ`. -/
theorem map_lazyAltCodingSubMap_invMeasure {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    (lazyAltCoreInvMeasure β hβ).map (lazyAltCodingSubMap β hβ) = lazyAltShiftInvMeasure β hβ := by
  rw [lazyAltCoreInvMeasure_def, Measure.map_map (measurable_lazyAltCodingSubMap β hβ)
    (altConjIcoMeasurableEquiv β).measurable]
  have hcomp : lazyAltCodingSubMap β hβ ∘ altConjIcoMeasurableEquiv β =
      altShiftReflectMeasurableEquiv β hβ ∘ altCodingSubMap β hβ :=
    funext fun z ↦ by simp [lazyAltCodingSubMap_def]
  rw [hcomp, ← Measure.map_map (altShiftReflectMeasurableEquiv β hβ).measurable
    (measurable_altCodingSubMap β hβ), ← altShiftInvMeasure_def, ← lazyAltShiftInvMeasure_def]
/-- Intertwining $(\theta_{\boldsymbol{\beta}} \circ \psi_{\boldsymbol{\beta}} \circ
\phi_{\boldsymbol{\beta}}^{-1}) \circ L_{\boldsymbol{\beta}} =
\sigma_p' \circ (\theta_{\boldsymbol{\beta}} \circ \psi_{\boldsymbol{\beta}} \circ
\phi_{\boldsymbol{\beta}}^{-1})$ on `lazyAltCoreDomain β`. -/
theorem lazyAltCodingSubMap_lazyAltBetaCoreSubMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    (z : lazyAltCoreDomain β) : lazyAltCodingSubMap β hβ (lazyAltBetaCoreSubMap β hβ z) =
      lazyAltShiftSubMap β hβ (lazyAltCodingSubMap β hβ z) := by
  have hz : altConjIcoMeasurableEquiv β ((altConjIcoMeasurableEquiv β).symm z) = z :=
    (altConjIcoMeasurableEquiv β).apply_symm_apply z
  have hconj : (altConjIcoMeasurableEquiv β).symm (lazyAltBetaCoreSubMap β hβ z) =
      altBetaIcoMap β ((altConjIcoMeasurableEquiv β).symm z) :=
    (altConjIcoMeasurableEquiv β).injective <| by
      rw [altConjIcoMeasurableEquiv_altBetaIcoMap hβ, hz,
        (altConjIcoMeasurableEquiv β).apply_symm_apply]
  rw [lazyAltCodingSubMap_def, hconj, altCodingSubMap_altBetaIcoMap,
    altShiftReflectMeasurableEquiv_altShiftSubMap, ← lazyAltCodingSubMap_def]
/-- **Isomorphism between the restricted lazy $\boldsymbol{\beta}$-system and the lazy
$\boldsymbol{\beta}$-shift**: $\theta_{\boldsymbol{\beta}} \circ \psi_{\boldsymbol{\beta}} \circ
\phi_{\boldsymbol{\beta}}^{-1}$ realizes a measurable dynamical isomorphism between
`(lazyAltBetaCoreSubMap β hβ, lazyAltCoreInvMeasure β hβ)` and
`(lazyAltShiftSubMap β hβ, lazyAltShiftInvMeasure β hβ)`. -/
theorem isomorphism_lazyCore_lazyShift {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsMeasurablyIsomorphic (lazyAltBetaCoreSubMap β hβ) (lazyAltCoreInvMeasure β hβ)
      (lazyAltShiftSubMap β hβ) (lazyAltShiftInvMeasure β hβ) := by
  let π : lazyAltShiftDomain β hβ → lazyAltCoreDomain β := fun w ↦
    altConjIcoMeasurableEquiv β (altDecodeSubMap β ((altShiftReflectMeasurableEquiv β hβ).symm w))
  have hπ : Measurable π := (altConjIcoMeasurableEquiv β).measurable.comp
    ((measurable_altDecodeSubMap hβ).comp (altShiftReflectMeasurableEquiv β hβ).symm.measurable)
  have hleft : ∀ z : lazyAltCoreDomain β, π (lazyAltCodingSubMap β hβ z) = z := fun z ↦ by
    dsimp only [π, lazyAltCodingSubMap_def]
    rw [MeasurableEquiv.symm_apply_apply, altDecodeSubMap_altCodingSubMap,
      MeasurableEquiv.apply_symm_apply]
  have hiso := (transport_along_leftInverse (measurable_lazyAltCodingSubMap β hβ) hπ hleft
    (lazyAltCodingSubMap_lazyAltBetaCoreSubMap hβ) (measurable_lazyAltShiftSubMap β hβ)
    (global_theorem_lazy_core hβ)).1
  rwa [map_lazyAltCodingSubMap_invMeasure hβ] at hiso
end ShiftIsomorphisms
end Papers.arxiv_2102_08627
