/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2102_08627.CompositionDynamics
public import Papers.arxiv_2102_08627.SystemTransport

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

/-!
# Invariant Measure, Ergodicity, Entropy, Density, and Digit Frequencies for Alternate Bases

Formalizes Sections 4.1, 4.3, and 4.4 of É. Charlier, C. Cisternino, and K. Dajani,
*Dynamical behavior of alternate base expansions* (`arXiv:2102.08627v1`):
1. **Product $\sigma$-algebra $\mathcal{T}_p$, transformation $T_{\boldsymbol{\beta}}$, fiber
   measures $\mu_{\boldsymbol{\beta}, i}$, and product measures $\mu_{\boldsymbol{\beta}},
   \lambda_p$**: `Papers.«arxiv-2102.08627».greedyAltDomainEquiv`,
   `Papers.«arxiv-2102.08627».measurableSet_prod_Ico_iff`,
   `Papers.«arxiv-2102.08627».altBetaIcoMap`, `Papers.«arxiv-2102.08627».altFiberMeasure`,
   `Papers.«arxiv-2102.08627».altLebMeasure`,
   `Papers.«arxiv-2102.08627».altInvMeasure`, `Papers.«arxiv-2102.08627».altFiberMeasure_eq_map`,
   `Papers.«arxiv-2102.08627».measurePreserving_altBetaIcoMap`, and
   `Papers.«arxiv-2102.08627».altInvMeasure_equiv_altLebMeasure`.
2. **Induced slice isomorphism, Kolmogorov–Sinai entropy, global ergodic theorem, and
   non-exactness**: `Papers.«arxiv-2102.08627».altSliceSet`,
   `Papers.«arxiv-2102.08627».altInducedMap`, `Papers.«arxiv-2102.08627».altInducedMeasure`,
   `Papers.«arxiv-2102.08627».altSliceMeasurableEquiv`,
   `Papers.«arxiv-2102.08627».isMeasurablyIsomorphic_induced_slice`,
   `Papers.«arxiv-2102.08627».kolmogorovSinaiEntropy_altBetaIcoMap`,
   `Papers.«arxiv-2102.08627».altLebMeasure_eq_zero_or_one_of_preimage`,
   `Papers.«arxiv-2102.08627».global_theorem_alternateBase`,
   `Papers.«arxiv-2102.08627».not_ergodic_iterate_p_of_one_lt`,
   `Papers.«arxiv-2102.08627».not_isExact_altBetaIcoMap_of_one_lt`, and
   `Papers.«arxiv-2102.08627».isExact_altBetaIcoMap_finOne`.
3. **Slice integration and Radon–Nikodym density formula**:
   `Papers.«arxiv-2102.08627».lintegral_altLebMeasure_slice`,
   `Papers.«arxiv-2102.08627».integral_altLebMeasure_slice`,
   `Papers.«arxiv-2102.08627».altInvDensity`,
   `Papers.«arxiv-2102.08627».altInvMeasure_eq_withDensity`, and
   `Papers.«arxiv-2102.08627».rnDeriv_altInvMeasure_ae_eq`.
4. **Almost-everywhere digit frequencies in greedy $\boldsymbol{\beta}$-expansions**:
   `Papers.«arxiv-2102.08627».ae_tendsto_digit_frequency_greedyAlt` and
   `Papers.«arxiv-2102.08627».ae_tendsto_digit_frequency_greedyAlt_Ico`.

## Main declarations
- `Papers.«arxiv-2102.08627».greedyAltDomainEquiv`,
  `Papers.«arxiv-2102.08627».measurableSet_prod_Ico_iff`,
  `Papers.«arxiv-2102.08627».altBetaIcoMap`, `Papers.«arxiv-2102.08627».measurable_altBetaIcoMap`,
  `Papers.«arxiv-2102.08627».altBetaIcoMap_iterate_apply`,
  `Papers.«arxiv-2102.08627».altBetaIcoMap_iterate_p_apply`.
- `Papers.«arxiv-2102.08627».altFiberMeasure`, `Papers.«arxiv-2102.08627».altLebMeasure`,
  `Papers.«arxiv-2102.08627».altInvMeasure`,
  `Papers.«arxiv-2102.08627».altFiberMeasure_eq_map`,
  `Papers.«arxiv-2102.08627».altFiberMeasure_eq_map_sub_one`,
  `Papers.«arxiv-2102.08627».isProbabilityMeasure_altLebMeasure`,
  `Papers.«arxiv-2102.08627».isProbabilityMeasure_altInvMeasure`,
  `Papers.«arxiv-2102.08627».measurePreserving_altBetaIcoMap`,
  `Papers.«arxiv-2102.08627».greedyDynamicalSystem_altBetaIcoMap`,
  `Papers.«arxiv-2102.08627».altInvMeasure_equiv_altLebMeasure`.
- `Papers.«arxiv-2102.08627».altSliceSet`, `Papers.«arxiv-2102.08627».altInducedMap`,
  `Papers.«arxiv-2102.08627».altInducedMeasure`,
  `Papers.«arxiv-2102.08627».altSliceMeasurableEquiv`,
  `Papers.«arxiv-2102.08627».measurePreserving_altSliceMeasurableEquiv`,
  `Papers.«arxiv-2102.08627».measurePreserving_altInducedMap`,
  `Papers.«arxiv-2102.08627».isMeasurablyIsomorphic_induced_slice`,
  `Papers.«arxiv-2102.08627».kolmogorovSinaiEntropy_altBetaIcoMap`.
- `Papers.«arxiv-2102.08627».altLebMeasure_eq_zero_or_one_of_preimage`,
  `Papers.«arxiv-2102.08627».ergodic_altBetaIcoMap`,
  `Papers.«arxiv-2102.08627».eq_altInvMeasure_of_ac`,
  `Papers.«arxiv-2102.08627».existsUnique_altInvMeasure`,
  `Papers.«arxiv-2102.08627».global_theorem_alternateBase`,
  `Papers.«arxiv-2102.08627».not_ergodic_iterate_p_of_one_lt`,
  `Papers.«arxiv-2102.08627».not_isExact_altBetaIcoMap_of_one_lt`,
  `Papers.«arxiv-2102.08627».isExact_altBetaIcoMap_finOne`.
- `Papers.«arxiv-2102.08627».lintegral_altLebMeasure_slice`,
  `Papers.«arxiv-2102.08627».integral_altLebMeasure_slice`,
  `Papers.«arxiv-2102.08627».altInvDensity`,
  `Papers.«arxiv-2102.08627».altInvMeasure_eq_withDensity`,
  `Papers.«arxiv-2102.08627».rnDeriv_altInvMeasure_ae_eq`.
- `Papers.«arxiv-2102.08627».ae_tendsto_digit_frequency_greedyAlt`,
  `Papers.«arxiv-2102.08627».ae_tendsto_digit_frequency_greedyAlt_Ico`.

## Source correspondence
Corresponds to `Charlier-Cisternino-Dajani.tex`
(`arXiv:2102.08627v1`):
- Section 4.1 (`Lem : Julien`, `Pro : MuBInvariant`, `Cor : GreedyDynamicalSystem`, `Pro : Equiv`,
  `Lem : Entropy`, `Pro : Entropy`, `Pro : pseudo-Ergodic`, `Thm : GlobalTheoremAlternateBase`,
  non-exactness remark line 1140): `altFiberMeasure_eq_map`, `altFiberMeasure_eq_map_sub_one`,
  `measurePreserving_altBetaIcoMap`, `greedyDynamicalSystem_altBetaIcoMap`,
  `altInvMeasure_equiv_altLebMeasure`, `isMeasurablyIsomorphic_induced_slice`,
  `kolmogorovSinaiEntropy_altBetaIcoMap`, `altLebMeasure_eq_zero_or_one_of_preimage`,
  `global_theorem_alternateBase`, `not_ergodic_iterate_p_of_one_lt`,
  `not_isExact_altBetaIcoMap_of_one_lt`, `isExact_altBetaIcoMap_finOne`.
- Section 4.3 (`Lem : Samuel`, `Pro : DensityMuB`, `Eq : densite`):
  `lintegral_altLebMeasure_slice`, `integral_altLebMeasure_slice`, `altInvDensity`,
  `altInvMeasure_eq_withDensity`, `rnDeriv_altInvMeasure_ae_eq`.
- Section 4.4 (`Section : Frequencies`, line 1321):
  `ae_tendsto_digit_frequency_greedyAlt`, `ae_tendsto_digit_frequency_greedyAlt_Ico`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_08627

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

open Dynamics

/-! ### 1. Carrier equivalence, product $\sigma$-algebra, and greedy transformation -/
section CarrierAndMap

/-- Canonical measurable equivalence between `Fin p × Set.Ico (0 : ℝ) 1` and the subtype
`greedyAltDomain p` of `Fin p × ℝ`. -/
noncomputable def greedyAltDomainEquiv (p : ℕ) :
    Fin p × Ico (0 : ℝ) 1 ≃ᵐ greedyAltDomain p where
  toFun z := ⟨(z.1, z.2.1), mem_greedyAltDomain_iff.mpr z.2.2⟩
  invFun w := (w.1.1, ⟨w.1.2, mem_greedyAltDomain_iff.mp w.2⟩)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subtype.ext rfl)
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl rfl)
  measurable_toFun :=
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)).subtype_mk
  measurable_invFun :=
    (measurable_fst.comp measurable_subtype_coe).prodMk
      ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
@[simp] lemma greedyAltDomainEquiv_apply (p : ℕ) (z : Fin p × Ico (0 : ℝ) 1) :
    ((greedyAltDomainEquiv p z) : Fin p × ℝ) = (z.1, z.2.1) := rfl
@[simp] lemma greedyAltDomainEquiv_symm_apply_fst (p : ℕ) (w : greedyAltDomain p) :
    ((greedyAltDomainEquiv p).symm w).1 = w.1.1 := rfl
@[simp] lemma greedyAltDomainEquiv_symm_apply_snd_coe (p : ℕ) (w : greedyAltDomain p) :
    (((greedyAltDomainEquiv p).symm w).2 : ℝ) = w.1.2 := rfl

/-- The canonical product $\sigma$-algebra on `Fin p × Set.Ico (0 : ℝ) 1` coincides with the
paper's $\sigma$-algebra $\mathcal{T}_p = \{\bigcup_{i=0}^{p-1} (\{i\} \times B_i) \mid
\forall i,\, B_i \in \mathcal{B}([0, 1))\}$. -/
theorem measurableSet_prod_Ico_iff {p : ℕ} {A : Set (Fin p × Ico (0 : ℝ) 1)} :
    MeasurableSet A ↔
      ∃ B : Fin p → Set (Ico (0 : ℝ) 1),
        (∀ i : Fin p, MeasurableSet (B i)) ∧
          A = ⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ B i := by
  refine ⟨fun hA ↦ ⟨fun i ↦ Prod.mk i ⁻¹' A,
      fun i ↦ hA.preimage (measurable_const.prodMk measurable_id), ?_⟩,
    fun ⟨B, hB, hEq⟩ ↦ hEq ▸ MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hB i)⟩
  ext ⟨i, x⟩; simp

variable {p : ℕ} [NeZero p]

/-- The greedy $\boldsymbol{\beta}$-transformation $T_{\boldsymbol{\beta}}(i, x) =
(i + 1, T_{\beta_i}(x))$ on `Fin p × Set.Ico (0 : ℝ) 1`. -/
noncomputable def altBetaIcoMap (β : Fin p → ℝ)
    (z : Fin p × Ico (0 : ℝ) 1) : Fin p × Ico (0 : ℝ) 1 :=
  (z.1 + 1, restrictIcoMap (betaMap (β z.1)) z.2)
lemma altBetaIcoMap_def (β : Fin p → ℝ) (z : Fin p × Ico (0 : ℝ) 1) :
    altBetaIcoMap β z = (z.1 + 1, restrictIcoMap (betaMap (β z.1)) z.2) := rfl
@[simp] lemma altBetaIcoMap_apply (β : Fin p → ℝ) (i : Fin p) (x : Ico (0 : ℝ) 1) :
    altBetaIcoMap β (i, x) = (i + 1, restrictIcoMap (betaMap (β i)) x) := rfl
@[simp] lemma altBetaIcoMap_fst (β : Fin p → ℝ) (z : Fin p × Ico (0 : ℝ) 1) :
    (altBetaIcoMap β z).1 = z.1 + 1 := rfl
@[simp] lemma altBetaIcoMap_snd (β : Fin p → ℝ) (z : Fin p × Ico (0 : ℝ) 1) :
    (altBetaIcoMap β z).2 = restrictIcoMap (betaMap (β z.1)) z.2 := rfl

/-- `greedyAltDomainEquiv p` intertwines `altBetaIcoMap β` with `altBetaMap β`. -/
lemma greedyAltDomainEquiv_altBetaIcoMap (β : Fin p → ℝ) (z : Fin p × Ico (0 : ℝ) 1) :
    ((greedyAltDomainEquiv p (altBetaIcoMap β z)) : Fin p × ℝ) =
      altBetaMap β (greedyAltDomainEquiv p z) := by
  rcases z with ⟨i, x⟩; simp [coe_restrictIcoMap_of_mem (betaMap_mem_Ico _ _)]

/-- `altBetaIcoMap β` is measurable with respect to $\mathcal{T}_p$. -/
theorem measurable_altBetaIcoMap (β : Fin p → ℝ) : Measurable (altBetaIcoMap β) := by
  intro A hA
  have hpre : altBetaIcoMap β ⁻¹' A =
      ⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ
        (restrictIcoMap (betaMap (β i)) ⁻¹' (Prod.mk (i + 1) ⁻¹' A)) := by
    ext ⟨i, x⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod
    ((measurable_restrictIcoMap (measurable_betaMap (β i)))
      (hA.preimage (measurable_const.prodMk measurable_id)))

/-- Explicit formula for the $n$-th iterate of `altBetaIcoMap β` in terms of `seqGreedyCompose`. -/
theorem altBetaIcoMap_iterate_apply (β : Fin p → ℝ) (n : ℕ) (i : Fin p) (x : Ico (0 : ℝ) 1) :
    (altBetaIcoMap β)^[n] (i, x) =
      (i + Fin.ofNat p n,
        restrictIcoMap (seqGreedyCompose (cyclicBase (shiftBase β i.1)) n) x) := by
  induction n with
  | zero =>
    have hid : seqGreedyCompose (cyclicBase (shiftBase β i.1)) 0 = id :=
      funext (seqGreedyCompose_zero _)
    simp [hid]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, altBetaIcoMap_apply]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [add_assoc]
      exact congrArg (i + ·) (Fin.ext (by simp [Fin.val_add, Nat.add_mod]))
    · rw [coe_restrictIcoMap_of_mem (betaMap_mem_Ico _ _),
        coe_restrictIcoMap_of_mem (seqGreedyCompose_mem_Ico _ x.2 n),
        coe_restrictIcoMap_of_mem (seqGreedyCompose_mem_Ico _ x.2 (n + 1)), seqGreedyCompose_succ]
      have hbase : β (i + Fin.ofNat p n) = cyclicBase (shiftBase β i.1) n := by
        rw [cyclicBase_shiftBase, ← cyclicBase_fin_val β (i + Fin.ofNat p n),
          cyclicBase_def, cyclicBase_def]
        exact congrArg β (Fin.ext (by simp [Fin.val_add, Nat.add_mod_mod]))
      rw [hbase]

/-- The $p$-th iterate of `altBetaIcoMap β` fixes every fiber index $i$ and acts on the second
coordinate as $T_{\beta_{i-1}} \circ \cdots \circ T_{\beta_{i-p}}$. -/
theorem altBetaIcoMap_iterate_p_apply (β : Fin p → ℝ) (i : Fin p) (x : Ico (0 : ℝ) 1) :
    (altBetaIcoMap β)^[p] (i, x) =
      (i, restrictIcoMap (seqGreedyCompose (cyclicBase (shiftBase β i.1)) p) x) := by
  rw [altBetaIcoMap_iterate_apply, show Fin.ofNat p p = 0 from Fin.ext (by simp), add_zero]

/-- Cyclic index alignment confirming $\beta_{(i + k) \bmod p} = \beta_{(i - p + k) \bmod p}$. -/
lemma cyclicBase_shiftBase_eq_cyclicBaseZ_sub (β : Fin p → ℝ) (i : Fin p) (k : ℕ) :
    cyclicBase (shiftBase β i.1) k = cyclicBaseZ β ((i.1 : ℤ) - (p : ℤ) + (k : ℤ)) := by
  rw [cyclicBase_shiftBase, ← cyclicBaseZ_natCast, Int.natCast_add,
    show (i.1 : ℤ) - (p : ℤ) + (k : ℤ) = ((i.1 : ℤ) + (k : ℤ)) - (p : ℤ) by ring,
    cyclicBaseZ_sub_self]

end CarrierAndMap

/-! ### 2. Fiber measures, product measures, invariance, and equivalence -/

section MeasuresAndInvariance

private lemma isProbabilityMeasure_restrictIcoVolume :
    IsProbabilityMeasure (restrictIcoMeasure (volume : Measure ℝ)) :=
  ⟨by rw [restrictIcoMeasure_apply _ MeasurableSet.univ, Subtype.coe_image_univ,
        Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

/-- The $p$-Lebesgue measure $\lambda_p$ on `Fin p × Set.Ico (0 : ℝ) 1`, assigning
$\frac{1}{p} \sum_{i=0}^{p-1} \lambda(B_i)$ to $\bigcup_{i=0}^{p-1} (\{i\} \times B_i)$. -/
noncomputable def altLebMeasure (p : ℕ) : Measure (Fin p × Ico (0 : ℝ) 1) :=
  finAvgMeasure fun _ : Fin p ↦ restrictIcoMeasure (volume : Measure ℝ)
lemma altLebMeasure_def (p : ℕ) :
    altLebMeasure p = finAvgMeasure fun _ : Fin p ↦ restrictIcoMeasure (volume : Measure ℝ) := rfl
@[simp] lemma altLebMeasure_apply {p : ℕ} {A : Set (Fin p × Ico (0 : ℝ) 1)} (hA : MeasurableSet A) :
    altLebMeasure p A =
      (p : ℝ≥0∞)⁻¹ * ∑ i : Fin p, restrictIcoMeasure (volume : Measure ℝ) (Prod.mk i ⁻¹' A) :=
  finAvgMeasure_apply _ hA

variable {p : ℕ} [NeZero p]

/-- `altLebMeasure p` is a probability measure on `Fin p × Set.Ico (0 : ℝ) 1`. -/
theorem isProbabilityMeasure_altLebMeasure : IsProbabilityMeasure (altLebMeasure p) := by
  have := isProbabilityMeasure_restrictIcoVolume
  exact isProbabilityMeasure_finAvgMeasure _

/-- The $i$-th fiber invariant probability measure $\mu_{\boldsymbol{\beta}, i}$ on $[0, 1)$,
defined as the unique AC invariant probability measure for
$T_{\beta_{i-1}} \circ \cdots \circ T_{\beta_{i-p}}$. -/
noncomputable def altFiberMeasure (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : Fin p) :
    Measure (Ico (0 : ℝ) 1) :=
  seqGreedyMeasure (cyclicBase (shiftBase β i.1)) p (NeZero.pos p)
    (fun _ _ ↦ cyclicBase_one_lt (shiftBase_one_lt hβ i.1) _)
lemma altFiberMeasure_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (i : Fin p) :
    altFiberMeasure β hβ i =
      seqGreedyMeasure (cyclicBase (shiftBase β i.1)) p (NeZero.pos p)
        (fun _ _ ↦ cyclicBase_one_lt (shiftBase_one_lt hβ i.1) _) := rfl
/-- Each fiber measure `altFiberMeasure β hβ i` is a probability measure on `[0, 1)`. -/
theorem isProbabilityMeasure_altFiberMeasure {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (i : Fin p) :
    IsProbabilityMeasure (altFiberMeasure β hβ i) :=
  isProbabilityMeasure_seqGreedyMeasure (NeZero.pos p) _

/-- The $T_{\boldsymbol{\beta}}$-invariant probability measure $\mu_{\boldsymbol{\beta}}$ on
`Fin p × Set.Ico (0 : ℝ) 1`, averaging the fiber measures $\mu_{\boldsymbol{\beta}, i}$. -/
noncomputable def altInvMeasure (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measure (Fin p × Ico (0 : ℝ) 1) :=
  finAvgMeasure (altFiberMeasure β hβ)
lemma altInvMeasure_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    altInvMeasure β hβ = finAvgMeasure (altFiberMeasure β hβ) := rfl
@[simp] lemma altInvMeasure_apply {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {A : Set (Fin p × Ico (0 : ℝ) 1)} (hA : MeasurableSet A) :
    altInvMeasure β hβ A =
      (p : ℝ≥0∞)⁻¹ * ∑ i : Fin p, altFiberMeasure β hβ i (Prod.mk i ⁻¹' A) :=
  finAvgMeasure_apply _ hA
/-- `altInvMeasure β hβ` is a probability measure on `Fin p × Set.Ico (0 : ℝ) 1`. -/
theorem isProbabilityMeasure_altInvMeasure {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsProbabilityMeasure (altInvMeasure β hβ) := by
  have : ∀ i, IsProbabilityMeasure (altFiberMeasure β hβ i) :=
    isProbabilityMeasure_altFiberMeasure hβ
  exact isProbabilityMeasure_finAvgMeasure _

/-- **Fiber pushforward relation**: for every $i \in \mathrm{Fin}\,p$, pushing
$\mu_{\boldsymbol{\beta}, i}$ forward along $T_{\beta_i}$ yields
$\mu_{\boldsymbol{\beta}, i + 1}$. -/
theorem altFiberMeasure_eq_map {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (i : Fin p) :
    altFiberMeasure β hβ (i + 1) =
      (altFiberMeasure β hβ i).map (restrictIcoMap (betaMap (β i))) := by
  let step : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1 := restrictIcoMap (betaMap (β i))
  let Si : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1 :=
    restrictIcoMap (seqGreedyCompose (cyclicBase (shiftBase β i.1)) p)
  let Ssucc : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1 :=
    restrictIcoMap (seqGreedyCompose (cyclicBase (shiftBase β (i + 1).1)) p)
  have hstep_meas : Measurable step := measurable_restrictIcoMap (measurable_betaMap (β i))
  have hprob_i : IsProbabilityMeasure (altFiberMeasure β hβ i) :=
    isProbabilityMeasure_altFiberMeasure hβ i
  have hprob_map : IsProbabilityMeasure ((altFiberMeasure β hβ i).map step) :=
    (Measure.isProbabilityMeasure_map_iff hstep_meas.aemeasurable).mpr hprob_i
  have hac_map : (altFiberMeasure β hβ i).map step ≪ restrictIcoMeasure (volume : Measure ℝ) :=
    Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ by
      rw [Measure.map_apply hstep_meas hB]
      exact seqGreedyMeasure_ac_leb (NeZero.pos p) _
        ((betaMap_nonsingular_leb (hβ i) hB).mp hB0)
  have hcomm : Ssucc ∘ step = step ∘ Si := funext fun x ↦ by
    have h1 : (altBetaIcoMap β)^[p + 1] (i, x) = (i + 1, Ssucc (step x)) := by
      rw [Function.iterate_succ_apply, altBetaIcoMap_apply, altBetaIcoMap_iterate_p_apply]
    have h2 : (altBetaIcoMap β)^[p + 1] (i, x) = (i + 1, step (Si x)) := by
      rw [Function.iterate_succ_apply', altBetaIcoMap_iterate_p_apply, altBetaIcoMap_apply]
    exact congrArg Prod.snd (h1.symm.trans h2)
  have hSi_mp := measurePreserving_seqGreedyMeasure (NeZero.pos p)
    (fun k _ ↦ cyclicBase_one_lt (shiftBase_one_lt hβ i.1) k)
  have hSsucc_meas := (measurePreserving_seqGreedyMeasure (NeZero.pos p)
    (fun k _ ↦ cyclicBase_one_lt (shiftBase_one_lt hβ (i + 1).1) k)).measurable
  have hmp_map : MeasurePreserving Ssucc ((altFiberMeasure β hβ i).map step)
      ((altFiberMeasure β hβ i).map step) :=
    ⟨hSsucc_meas, by
      rw [Measure.map_map hSsucc_meas hstep_meas, hcomm,
        ← Measure.map_map hstep_meas hSi_mp.measurable, altFiberMeasure_def, hSi_mp.map_eq]⟩
  exact (eq_seqGreedyMeasure_of_ac (NeZero.pos p)
    (fun k _ ↦ cyclicBase_one_lt (shiftBase_one_lt hβ (i + 1).1) k) hac_map hmp_map).symm

/-- Predecessor-indexed form of the fiber pushforward relation:
$\mu_{\boldsymbol{\beta}, i} = \mu_{\boldsymbol{\beta}, i - 1} \circ T_{\beta_{i - 1}}^{-1}$. -/
theorem altFiberMeasure_eq_map_sub_one {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (i : Fin p) :
    altFiberMeasure β hβ i =
      (altFiberMeasure β hβ (i - 1)).map (restrictIcoMap (betaMap (β (i - 1)))) := by
  simpa only [sub_add_cancel] using altFiberMeasure_eq_map hβ (i - 1)

/-- **$T_{\boldsymbol{\beta}}$-invariance of $\mu_{\boldsymbol{\beta}}$**: `altBetaIcoMap β`
preserves `altInvMeasure β hβ`. -/
theorem measurePreserving_altBetaIcoMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    MeasurePreserving (altBetaIcoMap β) (altInvMeasure β hβ) (altInvMeasure β hβ) := by
  have hT := measurable_altBetaIcoMap β
  refine ⟨hT, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hT hA, altInvMeasure_apply hβ (hT hA), altInvMeasure_apply hβ hA]
  congr 1
  have hterm : ∀ j : Fin p,
      altFiberMeasure β hβ j (Prod.mk j ⁻¹' (altBetaIcoMap β ⁻¹' A)) =
        altFiberMeasure β hβ (j + 1) (Prod.mk (j + 1) ⁻¹' A) := fun j ↦ by
    have hB : MeasurableSet (Prod.mk (j + 1) ⁻¹' A) :=
      hA.preimage (measurable_const.prodMk measurable_id)
    have hpre : Prod.mk j ⁻¹' (altBetaIcoMap β ⁻¹' A) =
        restrictIcoMap (betaMap (β j)) ⁻¹' (Prod.mk (j + 1) ⁻¹' A) := by ext x; simp
    rw [hpre, altFiberMeasure_eq_map hβ j,
      Measure.map_apply (measurable_restrictIcoMap (measurable_betaMap (β j))) hB]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin p))
    (fun i : Fin p ↦ altFiberMeasure β hβ i (Prod.mk i ⁻¹' A))

/-- `(Fin p × Set.Ico (0 : ℝ) 1, altInvMeasure β hβ, altBetaIcoMap β)` is a measure-preserving
probability dynamical system. -/
theorem greedyDynamicalSystem_altBetaIcoMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsProbabilityMeasure (altInvMeasure β hβ) ∧
      MeasurePreserving (altBetaIcoMap β) (altInvMeasure β hβ) (altInvMeasure β hβ) :=
  ⟨isProbabilityMeasure_altInvMeasure hβ, measurePreserving_altBetaIcoMap hβ⟩

/-- **Measure equivalence between $\mu_{\boldsymbol{\beta}}$ and $\lambda_p$**:
`altInvMeasure β hβ` and `altLebMeasure p` are mutually absolutely continuous on $\mathcal{T}_p$. -/
theorem altInvMeasure_equiv_altLebMeasure {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    altInvMeasure β hβ ≪ altLebMeasure p ∧ altLebMeasure p ≪ altInvMeasure β hβ :=
  ⟨(finAvgMeasure_absolutelyContinuous_iff _ _).mpr fun _ ↦
      seqGreedyMeasure_ac_leb (NeZero.pos p) _,
   (finAvgMeasure_absolutelyContinuous_iff _ _).mpr fun _ ↦
      leb_ac_seqGreedyMeasure (NeZero.pos p) _⟩

end MeasuresAndInvariance

/-! ### 3. Induced slice isomorphism, Kolmogorov–Sinai entropy, ergodicity, and non-exactness -/

section EntropyErgodicityAndNonExactness

/-- The $i$-th horizontal slice $\{i\} \times [0, 1)$ in `Fin p × Set.Ico (0 : ℝ) 1`. -/
def altSliceSet (p : ℕ) (i : Fin p) : Set (Fin p × Ico (0 : ℝ) 1) :=
  ({i} : Set (Fin p)) ×ˢ Set.univ
lemma altSliceSet_def (p : ℕ) (i : Fin p) :
    altSliceSet p i = ({i} : Set (Fin p)) ×ˢ Set.univ := rfl
@[simp, grind =] lemma mem_altSliceSet_iff {p : ℕ} {i : Fin p} {z : Fin p × Ico (0 : ℝ) 1} :
    z ∈ altSliceSet p i ↔ z.1 = i := by simp [altSliceSet]
lemma measurableSet_altSliceSet {p : ℕ} (i : Fin p) : MeasurableSet (altSliceSet p i) :=
  (measurableSet_singleton i).prod MeasurableSet.univ

/-- Measurable equivalence $\delta_i|_{[0, 1)} : [0, 1) \simeqᵐ \{i\} \times [0, 1)$ sending
$x \mapsto (i, x)$. -/
def altSliceMeasurableEquiv (p : ℕ) (i : Fin p) : Ico (0 : ℝ) 1 ≃ᵐ altSliceSet p i where
  toFun x := ⟨(i, x), mem_altSliceSet_iff.mpr rfl⟩
  invFun z := z.1.2
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (mem_altSliceSet_iff.mp z.2).symm rfl)
  measurable_toFun := (measurable_const.prodMk measurable_id).subtype_mk
  measurable_invFun := measurable_snd.comp measurable_subtype_coe
@[simp] lemma coe_altSliceMeasurableEquiv {p : ℕ} (i : Fin p) (x : Ico (0 : ℝ) 1) :
    ((altSliceMeasurableEquiv p i x) : Fin p × Ico (0 : ℝ) 1) = (i, x) := rfl
@[simp] lemma altSliceMeasurableEquiv_symm_apply {p : ℕ} (i : Fin p) (z : altSliceSet p i) :
    (altSliceMeasurableEquiv p i).symm z = z.1.2 := rfl

variable {p : ℕ} [NeZero p]

/-- The induced first-return transformation $T_{\boldsymbol{\beta}, i} =
(T_{\boldsymbol{\beta}}^p)|_{\{i\} \times [0, 1)}$ on `altSliceSet p i`. -/
noncomputable def altInducedMap (β : Fin p → ℝ) (i : Fin p) (z : altSliceSet p i) :
    altSliceSet p i :=
  ⟨(altBetaIcoMap β)^[p] z.1, by
    rcases z with ⟨⟨j, x⟩, hj⟩; rw [mem_altSliceSet_iff] at hj ⊢
    dsimp only at hj; subst hj; rw [altBetaIcoMap_iterate_p_apply]⟩
lemma altInducedMap_def (β : Fin p → ℝ) (i : Fin p) (z : altSliceSet p i) :
    (altInducedMap β i z : Fin p × Ico (0 : ℝ) 1) = (altBetaIcoMap β)^[p] z.1 := rfl
@[simp] lemma coe_altInducedMap (β : Fin p → ℝ) (i : Fin p) (z : altSliceSet p i) :
    (altInducedMap β i z : Fin p × Ico (0 : ℝ) 1) = (altBetaIcoMap β)^[p] z.1 := rfl

/-- The normalized induced probability measure $\nu_{\boldsymbol{\beta}, i}(E) =
p \, \mu_{\boldsymbol{\beta}}(E)$ on `altSliceSet p i`. -/
noncomputable def altInducedMeasure (β : Fin p → ℝ) (hβ : ∀ j, 1 < β j) (i : Fin p) :
    Measure (altSliceSet p i) :=
  (p : ℝ≥0∞) • (altInvMeasure β hβ).comap Subtype.val
lemma altInducedMeasure_def (β : Fin p → ℝ) (hβ : ∀ j, 1 < β j) (i : Fin p) :
    altInducedMeasure β hβ i = (p : ℝ≥0∞) • (altInvMeasure β hβ).comap Subtype.val := rfl
@[simp] lemma altInducedMeasure_apply {β : Fin p → ℝ} (hβ : ∀ j, 1 < β j) (i : Fin p)
    {E : Set (altSliceSet p i)} (hE : MeasurableSet E) :
    altInducedMeasure β hβ i E = (p : ℝ≥0∞) * altInvMeasure β hβ (Subtype.val '' E) := by
  rw [altInducedMeasure_def, smul_apply, smul_eq_mul,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe
        (measurableSet_altSliceSet i)).measurableSet_image.mpr hs) _ hE]

/-- `altSliceMeasurableEquiv p i` intertwines `seqGreedyCompose` with `altInducedMap β i`. -/
lemma altSliceMeasurableEquiv_comp_seqGreedyCompose (β : Fin p → ℝ) (i : Fin p)
    (x : Ico (0 : ℝ) 1) :
    altSliceMeasurableEquiv p i
        (restrictIcoMap (seqGreedyCompose (cyclicBase (shiftBase β i.1)) p) x) =
      altInducedMap β i (altSliceMeasurableEquiv p i x) := by
  apply Subtype.ext
  rw [coe_altSliceMeasurableEquiv, coe_altInducedMap, coe_altSliceMeasurableEquiv,
    altBetaIcoMap_iterate_p_apply]

/-- `altSliceMeasurableEquiv p i` pushes `altFiberMeasure β hβ i` forward to
`altInducedMeasure β hβ i`. -/
theorem measurePreserving_altSliceMeasurableEquiv {β : Fin p → ℝ} (hβ : ∀ j, 1 < β j)
    (i : Fin p) :
    MeasurePreserving (altSliceMeasurableEquiv p i)
      (altFiberMeasure β hβ i) (altInducedMeasure β hβ i) := by
  refine ⟨(altSliceMeasurableEquiv p i).measurable, Measure.ext fun E hE ↦ ?_⟩
  have hB : MeasurableSet (altSliceMeasurableEquiv p i ⁻¹' E) :=
    (altSliceMeasurableEquiv p i).measurable hE
  have himg : Subtype.val '' E =
      ({i} : Set (Fin p)) ×ˢ (altSliceMeasurableEquiv p i ⁻¹' E) := by
    ext ⟨j, x⟩
    simp only [mem_image, Subtype.exists, mem_altSliceSet_iff, mem_prod, mem_singleton_iff,
      Set.mem_preimage]
    exact ⟨fun ⟨⟨k, y⟩, hk, hE', hEq⟩ ↦ by cases hEq; dsimp only at hk; subst hk; exact ⟨rfl, hE'⟩,
      fun ⟨hji, hE'⟩ ↦ by subst hji; exact ⟨(j, x), rfl, hE', rfl⟩⟩
  rw [Measure.map_apply (altSliceMeasurableEquiv p i).measurable hE,
    altInducedMeasure_apply hβ i hE, himg, altInvMeasure_def,
    finAvgMeasure_apply_singleton_prod _ i hB, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne p)) (ENNReal.natCast_ne_top p),
    one_mul]

/-- `altInducedMeasure β hβ i` is a probability measure on `altSliceSet p i`. -/
theorem isProbabilityMeasure_altInducedMeasure {β : Fin p → ℝ} (hβ : ∀ j, 1 < β j) (i : Fin p) :
    IsProbabilityMeasure (altInducedMeasure β hβ i) := by
  have := isProbabilityMeasure_altFiberMeasure hβ i
  rw [← (measurePreserving_altSliceMeasurableEquiv hβ i).map_eq]
  exact (Measure.isProbabilityMeasure_map_iff
    (altSliceMeasurableEquiv p i).measurable.aemeasurable).mpr inferInstance

/-- `altInducedMap β i` is measurable and preserves `altInducedMeasure β hβ i`. -/
theorem measurePreserving_altInducedMap {β : Fin p → ℝ} (hβ : ∀ j, 1 < β j) (i : Fin p) :
    MeasurePreserving (altInducedMap β i)
      (altInducedMeasure β hβ i) (altInducedMeasure β hβ i) := by
  have hmeas : Measurable (altInducedMap β i) :=
    (((measurable_altBetaIcoMap β).iterate p).comp measurable_subtype_coe).subtype_mk
  have heq := measurePreserving_altSliceMeasurableEquiv hβ i
  have hSi := measurePreserving_seqGreedyMeasure (NeZero.pos p)
    (fun k _ ↦ cyclicBase_one_lt (shiftBase_one_lt hβ i.1) k)
  refine ⟨hmeas, ?_⟩
  rw [← heq.map_eq, Measure.map_map hmeas heq.measurable,
    show altInducedMap β i ∘ altSliceMeasurableEquiv p i =
      altSliceMeasurableEquiv p i ∘
        restrictIcoMap (seqGreedyCompose (cyclicBase (shiftBase β i.1)) p) from
      funext fun x ↦ (altSliceMeasurableEquiv_comp_seqGreedyCompose β i x).symm,
    ← Measure.map_map heq.measurable hSi.measurable, altFiberMeasure_def, hSi.map_eq]

/-- **Isomorphism between the $i$-th composition system and the induced slice system**:
for every $i \in \mathrm{Fin}\,p$, $\delta_i|_{[0, 1)}$ defines a measurable isomorphism between
$([0, 1), \mu_{\boldsymbol{\beta}, i}, T_{\beta_{i-1}} \circ \cdots \circ T_{\beta_{i-p}})$ and
$(\{i\} \times [0, 1), \nu_{\boldsymbol{\beta}, i}, T_{\boldsymbol{\beta}, i})$. -/
theorem isMeasurablyIsomorphic_induced_slice {β : Fin p → ℝ} (hβ : ∀ j, 1 < β j) (i : Fin p) :
    IsMeasurablyIsomorphic
      (restrictIcoMap (seqGreedyCompose (cyclicBase (shiftBase β i.1)) p))
      (altFiberMeasure β hβ i) (altInducedMap β i) (altInducedMeasure β hβ i) := by
  have heq := measurePreserving_altSliceMeasurableEquiv hβ i
  have hSi := measurePreserving_seqGreedyMeasure (NeZero.pos p)
    (fun k _ ↦ cyclicBase_one_lt (shiftBase_one_lt hβ i.1) k)
  exact IsMeasurablyIsomorphic.of_ae_inv_pair hSi.quasiMeasurePreserving heq
    (heq.symm (altSliceMeasurableEquiv p i))
    (Eventually.of_forall (altSliceMeasurableEquiv p i).symm_apply_apply)
    (Eventually.of_forall (altSliceMeasurableEquiv p i).apply_symm_apply)
    (Eventually.of_forall (altSliceMeasurableEquiv_comp_seqGreedyCompose β i))

private lemma baseProd_cyclicBase_shiftBase_zero_p (β : Fin p → ℝ) (i : Fin p) :
    baseProd (cyclicBase (shiftBase β i.1)) 0 p = ∏ j : Fin p, β j := by
  rw [baseProd_def, Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
  have hterm : (fun k : Fin p ↦ cyclicBase (shiftBase β i.1) k.1) = fun k : Fin p ↦ β (i + k) := by
    ext k
    rw [cyclicBase_shiftBase, ← cyclicBase_fin_val β (i + k), cyclicBase_def, cyclicBase_def]
    exact congrArg β (Fin.ext (by simp [Fin.val_add]))
  rw [hterm]; exact Equiv.prod_comp (Equiv.addLeft i) β

/-- **Kolmogorov–Sinai entropy of the greedy alternate-base transformation**:
the entropy of `(Fin p × Set.Ico (0 : ℝ) 1, altInvMeasure β hβ, altBetaIcoMap β)` equals
$\frac{1}{p} \log(\beta_{p-1} \cdots \beta_0)$. -/
theorem kolmogorovSinaiEntropy_altBetaIcoMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    kolmogorovSinaiEntropy (altBetaIcoMap β) (altInvMeasure β hβ) =
      ENNReal.ofReal ((p : ℝ)⁻¹ * Real.log (∏ i : Fin p, β i)) := by
  have : ∀ i, IsProbabilityMeasure (altFiberMeasure β hβ i) :=
    isProbabilityMeasure_altFiberMeasure hβ
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hent : kolmogorovSinaiEntropy (altBetaIcoMap β) (altInvMeasure β hβ) =
      (p : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.log (∏ j : Fin p, β j)) :=
    kolmogorovSinaiEntropy_cyclic_skew (altFiberMeasure β hβ) (measurePreserving_altBetaIcoMap hβ)
      (fun i ↦ restrictIcoMap (seqGreedyCompose (cyclicBase (shiftBase β i.1)) p))
      (fun i ↦ measurePreserving_seqGreedyMeasure (NeZero.pos p)
        (fun k _ ↦ cyclicBase_one_lt (shiftBase_one_lt hβ i.1) k))
      (fun ⟨i, x⟩ ↦ altBetaIcoMap_iterate_p_apply β i x)
      (fun i ↦ by
        rw [altFiberMeasure_def, kolmogorovSinaiEntropy_seqGreedyMeasure,
          baseProd_cyclicBase_shiftBase_zero_p])
  rw [hent, ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le),
    ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_natCast]

/-- **$p$-Lebesgue zero–one law for $T_{\boldsymbol{\beta}}$-invariant sets**:
every measurable set $A \in \mathcal{T}_p$ satisfying $T_{\boldsymbol{\beta}}^{-1}(A) = A$ has
$p$-Lebesgue measure `0` or `1`. -/
theorem altLebMeasure_eq_zero_or_one_of_preimage {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {A : Set (Fin p × Ico (0 : ℝ) 1)} (hA : MeasurableSet A)
    (hinv : altBetaIcoMap β ⁻¹' A = A) :
    altLebMeasure p A = 0 ∨ altLebMeasure p A = 1 := by
  let B : Fin p → Set (Ico (0 : ℝ) 1) := fun i ↦ Prod.mk i ⁻¹' A
  have hBm : ∀ i : Fin p, MeasurableSet (B i) :=
    fun i ↦ hA.preimage (measurable_const.prodMk measurable_id)
  have hstep : ∀ j : Fin p, restrictIcoMap (betaMap (β j)) ⁻¹' B (j + 1) = B j := fun j ↦ by
    ext x; simp only [B, Set.mem_preimage]; rw [← altBetaIcoMap_apply, ← Set.mem_preimage, hinv]
  have hiter_p : (altBetaIcoMap β)^[p] ⁻¹' A = A := by
    have hall : ∀ m : ℕ, (altBetaIcoMap β)^[m] ⁻¹' A = A := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ, preimage_comp, ih, hinv]
    exact hall p
  have hB_zo : ∀ i : Fin p,
      restrictIcoMeasure (volume : Measure ℝ) (B i) = 0 ∨
        restrictIcoMeasure (volume : Measure ℝ) (B i) = 1 := fun i ↦ by
    refine leb_eq_zero_or_one_of_preimage_seqGreedyCompose (NeZero.pos p)
      (fun k _ ↦ cyclicBase_one_lt (shiftBase_one_lt hβ i.1) k) (hBm i) ?_
    ext x; simp only [B, Set.mem_preimage]
    rw [← altBetaIcoMap_iterate_p_apply, ← Set.mem_preimage, hiter_p]
  have hzero_step : ∀ j : Fin p,
      restrictIcoMeasure (volume : Measure ℝ) (B (j + 1)) = 0 ↔
        restrictIcoMeasure (volume : Measure ℝ) (B j) = 0 := fun j ↦ by
    rw [betaMap_nonsingular_leb (hβ j) (hBm (j + 1)), hstep j]
  have hzero_nat : ∀ k : ℕ,
      restrictIcoMeasure (volume : Measure ℝ) (B (Fin.ofNat p k)) = 0 ↔
        restrictIcoMeasure (volume : Measure ℝ) (B 0) = 0 := fun k ↦ by
    induction k with
    | zero => rw [show Fin.ofNat p 0 = 0 from Fin.ext (by simp)]
    | succ k ih =>
      rw [show Fin.ofNat p (k + 1) = Fin.ofNat p k + 1 from
        Fin.ext (by simp [Fin.val_add, Nat.add_mod]), hzero_step, ih]
  have hzero_all : ∀ i : Fin p,
      restrictIcoMeasure (volume : Measure ℝ) (B i) = 0 ↔
        restrictIcoMeasure (volume : Measure ℝ) (B 0) = 0 := fun i ↦ by
    simpa only [show Fin.ofNat p i.1 = i from Fin.ext (Nat.mod_eq_of_lt i.2)] using hzero_nat i.1
  rcases hB_zo 0 with h0 | h1
  · left
    rw [altLebMeasure_apply hA, Finset.sum_eq_zero fun i _ ↦ (hzero_all i).mpr h0, mul_zero]
  · right
    have hall1 : ∀ i : Fin p, restrictIcoMeasure (volume : Measure ℝ) (B i) = 1 := fun i ↦
      (hB_zo i).resolve_left fun hi0 ↦ zero_ne_one (((hzero_all i).mp hi0).symm.trans h1)
    rw [altLebMeasure_apply hA, Finset.sum_congr rfl fun i _ ↦ hall1 i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne p)) (ENNReal.natCast_ne_top p)]

private lemma altLebMeasure_null_or_conull_of_preimage {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {A : Set (Fin p × Ico (0 : ℝ) 1)} (hA : MeasurableSet A)
    (hinv : altBetaIcoMap β ⁻¹' A = A) :
    altLebMeasure p A = 0 ∨ altLebMeasure p Aᶜ = 0 := by
  have := isProbabilityMeasure_altLebMeasure (p := p)
  simpa only [prob_compl_eq_zero_iff hA] using altLebMeasure_eq_zero_or_one_of_preimage hβ hA hinv

/-- **Ergodicity of `(altBetaIcoMap β, altInvMeasure β hβ)`**. -/
theorem ergodic_altBetaIcoMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    Ergodic (altBetaIcoMap β) (altInvMeasure β hβ) :=
  ergodic_of_forall_preimage_eq_of_absolutelyContinuous
    (fun _ hA hinv ↦ altLebMeasure_null_or_conull_of_preimage hβ hA hinv)
    (measurePreserving_altBetaIcoMap hβ) (altInvMeasure_equiv_altLebMeasure hβ).1

/-- **Uniqueness of $\mu_{\boldsymbol{\beta}}$**: any $T_{\boldsymbol{\beta}}$-invariant probability
measure on $\mathcal{T}_p$ that is absolutely continuous with respect to $\lambda_p$ equals
`altInvMeasure β hβ`. -/
theorem eq_altInvMeasure_of_ac {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {ν : Measure (Fin p × Ico (0 : ℝ) 1)} [IsProbabilityMeasure ν]
    (hν_ac : ν ≪ altLebMeasure p) (hν_mp : MeasurePreserving (altBetaIcoMap β) ν ν) :
    ν = altInvMeasure β hβ := by
  have := isProbabilityMeasure_altInvMeasure hβ
  exact eq_of_forall_preimage_eq_of_absolutelyContinuous
    (fun _ hA hinv ↦ altLebMeasure_null_or_conull_of_preimage hβ hA hinv)
    hν_mp (measurePreserving_altBetaIcoMap hβ) hν_ac (altInvMeasure_equiv_altLebMeasure hβ).1
/-- Existence and uniqueness formulation for `altInvMeasure β hβ`. -/
theorem existsUnique_altInvMeasure {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    ∃! ν : Measure (Fin p × Ico (0 : ℝ) 1),
      IsProbabilityMeasure ν ∧ ν ≪ altLebMeasure p ∧
        MeasurePreserving (altBetaIcoMap β) ν ν :=
  ⟨altInvMeasure β hβ,
    ⟨isProbabilityMeasure_altInvMeasure hβ, (altInvMeasure_equiv_altLebMeasure hβ).1,
      measurePreserving_altBetaIcoMap hβ⟩,
    fun _ ⟨hprob, hac, hmp⟩ ↦ @eq_altInvMeasure_of_ac p _ β hβ _ hprob hac hmp⟩
/-- **Global theorem for greedy alternate-base transformations**:
`altInvMeasure β hβ` is the unique $T_{\boldsymbol{\beta}}$-invariant probability measure on
$\mathcal{T}_p$ absolutely continuous with respect to $\lambda_p$; it is equivalent to $\lambda_p$,
ergodic, and has Kolmogorov–Sinai entropy $\frac{1}{p} \log(\beta_{p-1} \cdots \beta_0)$. -/
theorem global_theorem_alternateBase {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsProbabilityMeasure (altInvMeasure β hβ) ∧
      MeasurePreserving (altBetaIcoMap β) (altInvMeasure β hβ) (altInvMeasure β hβ) ∧
      (altInvMeasure β hβ ≪ altLebMeasure p ∧ altLebMeasure p ≪ altInvMeasure β hβ) ∧
      Ergodic (altBetaIcoMap β) (altInvMeasure β hβ) ∧
      (∀ ν : Measure (Fin p × Ico (0 : ℝ) 1),
        IsProbabilityMeasure ν → ν ≪ altLebMeasure p →
          MeasurePreserving (altBetaIcoMap β) ν ν → ν = altInvMeasure β hβ) ∧
      kolmogorovSinaiEntropy (altBetaIcoMap β) (altInvMeasure β hβ) =
        ENNReal.ofReal ((p : ℝ)⁻¹ * Real.log (∏ i : Fin p, β i)) :=
  ⟨isProbabilityMeasure_altInvMeasure hβ, measurePreserving_altBetaIcoMap hβ,
   altInvMeasure_equiv_altLebMeasure hβ, ergodic_altBetaIcoMap hβ,
   fun _ hprob hac hmp ↦ @eq_altInvMeasure_of_ac p _ β hβ _ hprob hac hmp,
   kolmogorovSinaiEntropy_altBetaIcoMap hβ⟩
/-- For $p > 1$, the $p$-th iterate $T_{\boldsymbol{\beta}}^p$ is **not** ergodic with respect to
$\mu_{\boldsymbol{\beta}}$, since $\{0\} \times [0, 1)$ is strictly
$T_{\boldsymbol{\beta}}^p$-invariant with measure $1 / p \notin \{0, 1\}$. -/
theorem not_ergodic_iterate_p_of_one_lt {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (hp : 1 < p) :
    ¬ Ergodic ((altBetaIcoMap β)^[p]) (altInvMeasure β hβ) := by
  have := isProbabilityMeasure_altInvMeasure hβ
  have := isProbabilityMeasure_altFiberMeasure hβ (0 : Fin p)
  intro herg
  let A : Set (Fin p × Ico (0 : ℝ) 1) := altSliceSet p 0
  have hAm : MeasurableSet A := measurableSet_altSliceSet 0
  have hinv : (altBetaIcoMap β)^[p] ⁻¹' A = A := by
    ext ⟨i, x⟩; simp [A, altBetaIcoMap_iterate_p_apply]
  have hμA : altInvMeasure β hβ A = (p : ℝ≥0∞)⁻¹ := by
    dsimp only [A]
    rw [altInvMeasure_def, altSliceSet_def,
      finAvgMeasure_apply_singleton_prod _ 0 MeasurableSet.univ, measure_univ, mul_one]
  rcases herg.measure_self_or_compl_eq_zero hAm.nullMeasurableSet (by rw [hinv]) with h0 | hc0
  · exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top p) (hμA ▸ h0)
  · have h1 : (p : ℝ≥0∞)⁻¹ = 1 := hμA ▸ (prob_compl_eq_zero_iff hAm).mp hc0
    have hp1 : p = 1 := Nat.cast_eq_one.mp (ENNReal.inv_eq_one.mp h1)
    omega
/-- For $p > 1$, the greedy alternate-base dynamical system
`(Fin p × Set.Ico (0 : ℝ) 1, altInvMeasure β hβ, altBetaIcoMap β)` is **not** Rokhlin exact. -/
theorem not_isExact_altBetaIcoMap_of_one_lt {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (hp : 1 < p) :
    ¬ IsExact (altBetaIcoMap β) (altInvMeasure β hβ) :=
  not_isExact_of_not_ergodic_iterate (by omega : 1 ≤ p) (not_ergodic_iterate_p_of_one_lt hβ hp)
/-- Sharpness of the $p > 1$ hypothesis: at $p = 1$, `(altBetaIcoMap β, altInvMeasure β hβ)` **is**
Rokhlin exact on `[Nontrivial (Fin 1 × Set.Ico (0 : ℝ) 1)]`. -/
theorem isExact_altBetaIcoMap_finOne {β : Fin 1 → ℝ} (hβ : ∀ i, 1 < β i) :
    IsExact (altBetaIcoMap β) (altInvMeasure β hβ) := by
  let e : Ico (0 : ℝ) 1 ≃ᵐ Fin 1 × Ico (0 : ℝ) 1 :=
    { toFun := fun x ↦ (0, x), invFun := Prod.snd, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, _⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl
      measurable_toFun := measurable_const.prodMk measurable_id
      measurable_invFun := measurable_snd }
  have hc0 : cyclicBase β 0 = β 0 := cyclicBase_fin_val β 0
  have hS : seqGreedyCompose (cyclicBase (shiftBase β (0 : Fin 1).1)) 1 = betaMap (β 0) := by
    ext x; rw [seqGreedyCompose_succ, seqGreedyCompose_zero, Fin.val_zero, shiftBase_zero, hc0]
  have hmp_e : MeasurePreserving e (altFiberMeasure β hβ 0) (altInvMeasure β hβ) :=
    ⟨e.measurable, Measure.ext fun A hA ↦ by
      rw [Measure.map_apply e.measurable hA, altInvMeasure_apply hβ hA,
        Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]; rfl⟩
  have hex0 : IsExact (restrictIcoMap (betaMap (β 0))) (altFiberMeasure β hβ 0) := by
    have h1 := isExact_seqGreedyMeasure (β := cyclicBase (shiftBase β (0 : Fin 1).1))
      (n := 1) le_rfl (fun k _ ↦ cyclicBase_one_lt (shiftBase_one_lt hβ (0 : Fin 1).1) k)
    rw [altFiberMeasure_def]
    simpa only [hS] using h1
  exact hmp_e.isExact_of_ae_semiconj hex0 (measurePreserving_altBetaIcoMap hβ)
    (Eventually.of_forall fun x ↦ Prod.ext (Subsingleton.elim _ _) (by simp [e]))
end EntropyErgodicityAndNonExactness

/-! ### 4. Slice integration and Radon–Nikodym density formula (Section 4.3) -/

section SliceIntegralAndDensity
/-- **Slice Lebesgue integration formula for $\lambda_p$**: for every $i \in \mathrm{Fin}\,p$,
measurable $B \subseteq [0, 1)$, and measurable $f : [0, 1) \to \mathbb{R}_{\ge 0}^\infty$,
$f \circ \pi_2$ is $\mathcal{T}_p$-measurable and
$\int_{\{i\} \times B}^- (f \circ \pi_2)\,d\lambda_p = \frac{1}{p} \int_B^- f\,d\lambda$. -/
theorem lintegral_altLebMeasure_slice {p : ℕ} (i : Fin p) {B : Set (Ico (0 : ℝ) 1)}
    (hB : MeasurableSet B) {f : Ico (0 : ℝ) 1 → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun z : Fin p × Ico (0 : ℝ) 1 ↦ f z.2) ∧
      ∫⁻ z in ({i} : Set (Fin p)) ×ˢ B, f z.2 ∂(altLebMeasure p) =
        (p : ℝ≥0∞)⁻¹ * ∫⁻ x in B, f x ∂(restrictIcoMeasure (volume : Measure ℝ)) :=
  ⟨hf.comp measurable_snd, lintegral_finAvgMeasure_slice _ i hB hf⟩
/-- Real-valued Bochner slice integration formula for $\lambda_p$. -/
theorem integral_altLebMeasure_slice {p : ℕ} (i : Fin p) {B : Set (Ico (0 : ℝ) 1)}
    (hB : MeasurableSet B) {f : Ico (0 : ℝ) 1 → ℝ} (hf : Measurable f) :
    ∫ z in ({i} : Set (Fin p)) ×ˢ B, f z.2 ∂(altLebMeasure p) =
      (p : ℝ)⁻¹ * ∫ x in B, f x ∂(restrictIcoMeasure (volume : Measure ℝ)) :=
  integral_finAvgMeasure_slice _ i hB hf
variable {p : ℕ} [NeZero p]
/-- Explicit Radon–Nikodym density
$\sum_{i=0}^{p-1} (\frac{d\mu_{\boldsymbol{\beta}, i}}{d\lambda} \circ \pi_2) \cdot
\chi_{\{i\} \times [0, 1)}$ of $\mu_{\boldsymbol{\beta}}$ with respect to $\lambda_p$. -/
noncomputable def altInvDensity (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (z : Fin p × Ico (0 : ℝ) 1) : ℝ≥0∞ :=
  ∑ i : Fin p,
    (({i} : Set (Fin p)) ×ˢ (Set.univ : Set (Ico (0 : ℝ) 1))).indicator
      (fun w ↦ (altFiberMeasure β hβ i).rnDeriv (restrictIcoMeasure (volume : Measure ℝ)) w.2) z
lemma altInvDensity_def (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) (z : Fin p × Ico (0 : ℝ) 1) :
    altInvDensity β hβ z =
      ∑ i : Fin p,
        (({i} : Set (Fin p)) ×ˢ (Set.univ : Set (Ico (0 : ℝ) 1))).indicator
          (fun w ↦ (altFiberMeasure β hβ i).rnDeriv
            (restrictIcoMeasure (volume : Measure ℝ)) w.2) z := rfl
@[simp] lemma altInvDensity_apply (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i)
    (i : Fin p) (x : Ico (0 : ℝ) 1) :
    altInvDensity β hβ (i, x) =
      (altFiberMeasure β hβ i).rnDeriv (restrictIcoMeasure (volume : Measure ℝ)) x :=
  (congrFun (fiberDensity_eq_sum_indicator
    fun j : Fin p ↦ (altFiberMeasure β hβ j).rnDeriv (restrictIcoMeasure (volume : Measure ℝ)))
    (i, x)).symm
/-- `altInvDensity β hβ` is $\mathcal{T}_p$-measurable. -/
theorem measurable_altInvDensity (β : Fin p → ℝ) (hβ : ∀ i, 1 < β i) :
    Measurable (altInvDensity β hβ) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    ((Measure.measurable_rnDeriv _ _).comp measurable_snd).indicator
      ((measurableSet_singleton i).prod MeasurableSet.univ)
/-- **Density formula for $\mu_{\boldsymbol{\beta}}$ with respect to $\lambda_p$**:
$\mu_{\boldsymbol{\beta}}$ equals `(altLebMeasure p).withDensity` applied to
$\sum_{i=0}^{p-1} (\frac{d\mu_{\boldsymbol{\beta}, i}}{d\lambda} \circ \pi_2) \cdot
\chi_{\{i\} \times [0, 1)}$. -/
theorem altInvMeasure_eq_withDensity {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    altInvMeasure β hβ =
      (altLebMeasure p).withDensity
        (fun z ↦ ∑ i : Fin p,
          (({i} : Set (Fin p)) ×ˢ (Set.univ : Set (Ico (0 : ℝ) 1))).indicator
            (fun w ↦ (altFiberMeasure β hβ i).rnDeriv
              (restrictIcoMeasure (volume : Measure ℝ)) w.2) z) := by
  have := isProbabilityMeasure_restrictIcoVolume
  have : ∀ i, IsProbabilityMeasure (altFiberMeasure β hβ i) :=
    isProbabilityMeasure_altFiberMeasure hβ
  have hfib : altFiberMeasure β hβ = fun i : Fin p ↦
      (restrictIcoMeasure (volume : Measure ℝ)).withDensity
        ((altFiberMeasure β hβ i).rnDeriv (restrictIcoMeasure (volume : Measure ℝ))) :=
    funext fun i ↦ (Measure.withDensity_rnDeriv_eq (altFiberMeasure β hβ i)
      (restrictIcoMeasure (volume : Measure ℝ))
      (seqGreedyMeasure_ac_leb (NeZero.pos p) _)).symm
  conv_lhs => rw [altInvMeasure_def, hfib]
  rw [finAvgMeasure_withDensity _ (fun i ↦ Measure.measurable_rnDeriv _ _), ← altLebMeasure_def]
  exact congrArg (altLebMeasure p).withDensity
    (fiberDensity_eq_sum_indicator
      fun i : Fin p ↦ (altFiberMeasure β hβ i).rnDeriv (restrictIcoMeasure (volume : Measure ℝ)))
/-- Almost-everywhere Radon–Nikodym derivative identification
$\frac{d\mu_{\boldsymbol{\beta}}}{d\lambda_p} =_{\lambda_p\text{-a.e.}}
\sum_{i=0}^{p-1} (\frac{d\mu_{\boldsymbol{\beta}, i}}{d\lambda} \circ \pi_2) \cdot
\chi_{\{i\} \times [0, 1)}$. -/
theorem rnDeriv_altInvMeasure_ae_eq {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    (altInvMeasure β hβ).rnDeriv (altLebMeasure p) =ᵐ[altLebMeasure p]
      fun z ↦ ∑ i : Fin p,
        (({i} : Set (Fin p)) ×ˢ (Set.univ : Set (Ico (0 : ℝ) 1))).indicator
          (fun w ↦ (altFiberMeasure β hβ i).rnDeriv
            (restrictIcoMeasure (volume : Measure ℝ)) w.2) z := by
  have := isProbabilityMeasure_altLebMeasure (p := p)
  rw [altInvMeasure_eq_withDensity hβ, ← funext (altInvDensity_def β hβ)]
  exact Measure.rnDeriv_withDensity (altLebMeasure p) (measurable_altInvDensity β hβ)
end SliceIntegralAndDensity

/-! ### 5. Digit frequencies in greedy $\boldsymbol{\beta}$-expansions (Section 4.4) -/

section DigitFrequencies
private lemma ae_slice_of_ae_finAvgMeasure {p : ℕ} {X : Type*} [MeasurableSpace X]
    (μs : Fin p → Measure X) (i : Fin p) {P : Fin p × X → Prop}
    (h : ∀ᵐ z ∂(finAvgMeasure μs), P z) :
    ∀ᵐ x ∂(μs i), P (i, x) := by
  let M : Set (Fin p × X) := toMeasurable (finAvgMeasure μs) {z | ¬ P z}
  have hM0 : finAvgMeasure μs M = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h
  rw [finAvgMeasure_apply μs (measurableSet_toMeasurable _ _), mul_eq_zero] at hM0
  have hsum0 := Finset.sum_eq_zero_iff.mp
    (hM0.resolve_left (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top p)))
  exact ae_iff.mpr <| measure_mono_null
    (fun x hx ↦ subset_toMeasurable (finAvgMeasure μs) {z | ¬ P z} hx)
    (hsum0 i (Finset.mem_univ i))
variable {p : ℕ} [NeZero p]
private lemma iterate_zero_mem_digitSet_iff {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    (d : ℕ) (x : Ico (0 : ℝ) 1) (k : ℕ) :
    (altBetaIcoMap β)^[k] (0, x) ∈
      (⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ
        (Subtype.val ⁻¹' Ico ((d : ℝ) / β i) (((d : ℝ) + 1) / β i))) ↔
      greedyDigit (cyclicBase β) x.1 k = d := by
  rw [altBetaIcoMap_iterate_apply, zero_add,
    show shiftBase β (0 : Fin p).1 = β by rw [Fin.val_zero, shiftBase_zero]]
  have hmem_iff :
      (Fin.ofNat p k, restrictIcoMap (seqGreedyCompose (cyclicBase β) k) x) ∈
        (⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ
          (Subtype.val ⁻¹' Ico ((d : ℝ) / β i) (((d : ℝ) + 1) / β i))) ↔
        seqGreedyCompose (cyclicBase β) k x.1 ∈
          Ico ((d : ℝ) / β (Fin.ofNat p k)) (((d : ℝ) + 1) / β (Fin.ofNat p k)) := by
    simp [coe_restrictIcoMap_of_mem (seqGreedyCompose_mem_Ico (cyclicBase β) x.2 k)]
  have hbase : β (Fin.ofNat p k) = cyclicBase β k := by
    rw [← cyclicBase_fin_val β (Fin.ofNat p k), cyclicBase_def, cyclicBase_def]
    exact congrArg β (Fin.ext (by simp))
  have hbk_pos : 0 < cyclicBase β k := cyclicBase_pos hβ k
  have hy_mem : seqGreedyCompose (cyclicBase β) k x.1 ∈ Ico (0 : ℝ) 1 :=
    seqGreedyCompose_mem_Ico (cyclicBase β) x.2 k
  rw [hmem_iff, hbase, mem_Ico, div_le_iff₀' hbk_pos, lt_div_iff₀' hbk_pos,
    ← Nat.floor_eq_iff (mul_nonneg hbk_pos.le hy_mem.1),
    greedyDigit_eq_floor_altBetaMap β x.2 k, ← seqGreedyCompose_cyclicBase_eq_altBetaMap_snd]
/-- **Almost-everywhere digit frequencies in greedy $\boldsymbol{\beta}$-expansions**:
for $\lambda$-almost every $x \in [0, 1)$ and simultaneously for **every** digit $d \in \mathbb{N}$,
the asymptotic frequency $\frac{1}{n} \#\{0 \le k < n \mid d_{\boldsymbol{\beta}}(x)_k = d\}$
converges to $\frac{1}{p} \sum_{i=0}^{p-1} \mu_{\boldsymbol{\beta}, i}\bigl([\frac{d}{\beta_i},
\frac{d+1}{\beta_i}) \cap [0, 1)\bigr)$. -/
theorem ae_tendsto_digit_frequency_greedyAlt {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    ∀ᵐ x ∂(restrictIcoMeasure (volume : Measure ℝ)), ∀ d : ℕ,
      Tendsto (fun n : ℕ ↦
        (((Finset.range n).filter fun k ↦ greedyDigit (cyclicBase β) x.1 k = d).card : ℝ) / (n : ℝ))
        atTop (𝓝 ((p : ℝ)⁻¹ * ∑ i : Fin p, (altFiberMeasure β hβ i).real
          (Subtype.val ⁻¹' Ico ((d : ℝ) / β i) (((d : ℝ) + 1) / β i)))) := by
  have := isProbabilityMeasure_altInvMeasure hβ
  have : ∀ i, IsProbabilityMeasure (altFiberMeasure β hβ i) :=
    isProbabilityMeasure_altFiberMeasure hβ
  rw [ae_all_iff]; intro d
  let I : Fin p → Set (Ico (0 : ℝ) 1) :=
    fun i ↦ Subtype.val ⁻¹' Ico ((d : ℝ) / β i) (((d : ℝ) + 1) / β i)
  have hIm : ∀ i : Fin p, MeasurableSet (I i) :=
    fun _ ↦ measurableSet_Ico.preimage measurable_subtype_coe
  let Ad : Set (Fin p × Ico (0 : ℝ) 1) := ⋃ i : Fin p, ({i} : Set (Fin p)) ×ˢ I i
  have hAdm : MeasurableSet Ad :=
    MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hIm i)
  have hreal_Ad : (altInvMeasure β hβ).real Ad =
      (p : ℝ)⁻¹ * ∑ i : Fin p, (altFiberMeasure β hβ i).real (I i) := by
    rw [measureReal_def, altInvMeasure_def, finAvgMeasure_apply_iUnion_slice _ hIm,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun i _ ↦ measure_ne_top (altFiberMeasure β hβ i) (I i)]; rfl
  have hae_leb := (altInvMeasure_equiv_altLebMeasure hβ).2.ae_le
    ((ergodic_altBetaIcoMap hβ).ae_tendsto_birkhoffAverage_indicator_prob hAdm)
  filter_upwards [ae_slice_of_ae_finAvgMeasure
    (fun _ : Fin p ↦ restrictIcoMeasure (volume : Measure ℝ)) 0 hae_leb] with x hx
  rw [hreal_Ad] at hx; refine hx.congr fun n ↦ ?_; classical
  change (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      Ad.indicator (1 : Fin p × Ico (0 : ℝ) 1 → ℝ) ((altBetaIcoMap β)^[k] (0, x)) = _
  rw [smul_eq_mul, inv_mul_eq_div]; congr 1
  have hterm : ∀ k ∈ Finset.range n,
      Ad.indicator (1 : Fin p × Ico (0 : ℝ) 1 → ℝ) ((altBetaIcoMap β)^[k] (0, x)) =
        if greedyDigit (cyclicBase β) x.1 k = d then (1 : ℝ) else 0 := fun k _ ↦ by
    have hiff := iterate_zero_mem_digitSet_iff hβ d x k
    by_cases hmem : (altBetaIcoMap β)^[k] (0, x) ∈ Ad
    · simp [hmem, hiff.mp hmem]
    · simp [hmem, show greedyDigit (cyclicBase β) x.1 k ≠ d from fun h ↦ hmem (hiff.mpr h)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
/-- Ambient Lebesgue-restriction formulation of `ae_tendsto_digit_frequency_greedyAlt` on
`volume.restrict (Set.Ico (0 : ℝ) 1)`. -/
theorem ae_tendsto_digit_frequency_greedyAlt_Ico {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), ∀ d : ℕ,
      Tendsto (fun n : ℕ ↦
        (((Finset.range n).filter fun k ↦ greedyDigit (cyclicBase β) x k = d).card : ℝ) / (n : ℝ))
        atTop (𝓝 ((p : ℝ)⁻¹ * ∑ i : Fin p, (altFiberMeasure β hβ i).real
          (Subtype.val ⁻¹' Ico ((d : ℝ) / β i) (((d : ℝ) + 1) / β i)))) := by
  have hlift : liftIcoMeasure (restrictIcoMeasure (volume : Measure ℝ)) =
      volume.restrict (Ico (0 : ℝ) 1) := by
    ext A hA
    rw [liftIcoMeasure_apply _ hA, restrictIcoMeasure_apply _ (hA.preimage measurable_subtype_coe),
      Subtype.image_preimage_coe, Measure.restrict_apply hA, inter_comm]
  rw [← hlift, liftIcoMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Ico).ae_map_iff]
  exact ae_tendsto_digit_frequency_greedyAlt hβ
end DigitFrequencies

end Papers.arxiv_2102_08627
