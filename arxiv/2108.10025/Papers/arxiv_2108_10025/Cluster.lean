module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pinaki Mandal and Souvik Roy,
"On percolation in a generalized backbend process", arXiv:2108.10025 (v1),
https://arxiv.org/abs/2108.10025. Original paper copyright (c) 2021 Pinaki Mandal
and Souvik Roy, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10025.BackbendPaths

import PaperLib.Probability.ContactProcessPhaseTransition.OrientedContour
import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Order.KonigLemma
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Open $\beta$-Backbend Clusters, Critical Probabilities, Kőnig Rays, and Supercriticality

This module defines open $\beta$-backbend clusters $C^\beta_{\widehat{\mathbb{V}}}(D)$,
percolation survival probabilities $\theta^\beta_{\widehat{\mathbb{V}}}(p)$, critical thresholds
$p^\beta_c(\widehat{\mathbb{V}})$, translation invariance along the boundary $v_d = 0$, the Kőnig
infinity lemma characterizing infinite clusters via infinite open $\beta$-backbend rays, and the
nontrivial upper bound $p^\beta_c(\mathbb{H}) < 1$ for $d \ge 2$.

## Main declarations

- `bccBackbendCluster`, `bccOriginCluster`, `bccTheta`, `bccCritProb`, `bccOrientedCritProb`,
  `bccOrdinaryCritProb`: open $\beta$-backbend clusters, percolation probabilities, and critical
  probabilities.
- `bondMeasure_real_infinite_bccBackbendCluster_translate`: translation invariance of the infinite
  cluster law along vertices with $v_d = 0$.
- `IsInfOpenBackbendRay`, `infinite_bccBackbendCluster_iff_exists_ray`,
  `infinite_bccOriginCluster_iff_exists_ray`: Kőnig ray equivalence for clusters from finite seed
  sets.
- `bccCritProb_halfSlab_two_one_lt_one`, `bccCritProb_halfSpace_lt_one`: supercritical survival in
  the half-slab $\mathbb{Q}_1^2$ and half-space $\mathbb{H}$ for $d \ge 2$.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- `\label{section model}`: `bccBackbendCluster`, `bccOriginCluster`, `bccTheta`, `bccCritProb`,
  `bccOrientedCritProb`, `bccOrdinaryCritProb`.
- `\label{remark critical prob half space is in 0 and 1}`: `bccCritProb_halfSlab_two_one_lt_one`,
  `bccCritProb_halfSpace_lt_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 1. Open $\beta$-Backbend Clusters, Survival Probabilities, and Critical Probabilities -/

section ClustersAndCriticalProb

private lemma isBackbend_to_isBCC {d : ℕ} {β : BackbendSeq} {Vhat : Set (BCCVertex d)}
    {x y : BCCVertex d} {π : List (BCCVertex d)} (h : IsBackbendPathFromTo β Vhat x y π) :
    IsBCCPath Vhat π :=
  (isBackbendPathFromTo_iff.mp h).2.1

private lemma isBackbend_head {d : ℕ} {β : BackbendSeq} {Vhat : Set (BCCVertex d)}
    {x y : BCCVertex d} {π : List (BCCVertex d)} (h : IsBackbendPathFromTo β Vhat x y π) :
    π.head? = some x :=
  (isBackbendPathFromTo_iff.mp h).2.2.1

private lemma isBackbend_getLast {d : ℕ} {β : BackbendSeq} {Vhat : Set (BCCVertex d)}
    {x y : BCCVertex d} {π : List (BCCVertex d)} (h : IsBackbendPathFromTo β Vhat x y π) :
    π.getLast? = some y :=
  (isBackbendPathFromTo_iff.mp h).2.2.2.1

private lemma isOpenBackbend_left {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {Vhat : Set (BCCVertex d)} {x y : BCCVertex d} {π : List (BCCVertex d)}
    (h : IsOpenBackbendPathFromTo ω β Vhat x y π) : IsBackbendPathFromTo β Vhat x y π :=
  (isOpenBackbendPathFromTo_iff.mp h).1

private lemma isOpenBackbend_right {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {Vhat : Set (BCCVertex d)} {x y : BCCVertex d} {π : List (BCCVertex d)}
    (h : IsOpenBackbendPathFromTo ω β Vhat x y π) : IsOpenBCCPath ω Vhat π :=
  (isOpenBackbendPathFromTo_iff.mp h).2

/-- Open $\beta$-backbend cluster $C^\beta_{\widehat{\mathbb{V}}}(D)(\omega) = \{y \in \mathbb{V}
\mid \exists x \in D,\, \pi,\, \text{open $\beta$-backbend path } \pi \text{ in }
\widehat{\mathbb{V}} \text{ from } x \text{ to } y\}$ from a seed set $D \subseteq \mathbb{V}$. -/
def bccBackbendCluster {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat D : Set (BCCVertex d)) : Set (BCCVertex d) :=
  {y | ∃ x ∈ D, ∃ π : List (BCCVertex d), IsOpenBackbendPathFromTo ω β Vhat x y π}

/-- Definitional expansion of `bccBackbendCluster`. -/
theorem bccBackbendCluster_def {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat D : Set (BCCVertex d)) :
    bccBackbendCluster ω β Vhat D =
      {y | ∃ x ∈ D, ∃ π : List (BCCVertex d), IsOpenBackbendPathFromTo ω β Vhat x y π} := (rfl)

@[simp, grind =]
theorem mem_bccBackbendCluster_iff {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {Vhat D : Set (BCCVertex d)} {y : BCCVertex d} :
    y ∈ bccBackbendCluster ω β Vhat D ↔
      ∃ x ∈ D, ∃ π : List (BCCVertex d), IsOpenBackbendPathFromTo ω β Vhat x y π := (Iff.rfl)

/-- Origin open $\beta$-backbend cluster $C^\beta_{\widehat{\mathbb{V}}}(\omega) =
C^\beta_{\widehat{\mathbb{V}}}(\{0\})(\omega)$. -/
def bccOriginCluster {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat : Set (BCCVertex d)) : Set (BCCVertex d) :=
  bccBackbendCluster ω β Vhat {0}

/-- Definitional expansion of `bccOriginCluster`. -/
theorem bccOriginCluster_def {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat : Set (BCCVertex d)) :
    bccOriginCluster ω β Vhat = bccBackbendCluster ω β Vhat {0} := (rfl)

@[simp, grind =]
theorem mem_bccOriginCluster_iff {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {Vhat : Set (BCCVertex d)} {y : BCCVertex d} :
    y ∈ bccOriginCluster ω β Vhat ↔
      ∃ π : List (BCCVertex d), IsOpenBackbendPathFromTo ω β Vhat 0 y π := by
  simp [bccOriginCluster_def]

theorem zero_mem_bccOriginCluster_iff {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {Vhat : Set (BCCVertex d)} :
    (0 : BCCVertex d) ∈ bccOriginCluster ω β Vhat ↔ (0 : BCCVertex d) ∈ Vhat := by
  rw [mem_bccOriginCluster_iff]
  refine ⟨fun ⟨π, hπ⟩ ↦ (isOpenBackbend_left hπ).start_mem, fun h0 ↦ ⟨[0], ?_⟩⟩
  simp [h0]

theorem bccBackbendCluster_subset {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat D : Set (BCCVertex d)) : bccBackbendCluster ω β Vhat D ⊆ Vhat := by
  rintro y ⟨_, _, π, hπ⟩
  exact (isOpenBackbend_left hπ).end_mem

theorem bccBackbendCluster_mono {d : ℕ} {ω₁ ω₂ : BCCBondConfig d} (hω : ω₁ ≤ ω₂)
    {β₁ β₂ : BackbendSeq} (hβ : β₁ ≤ β₂) {Vhat₁ Vhat₂ : Set (BCCVertex d)} (hV : Vhat₁ ⊆ Vhat₂)
    {D₁ D₂ : Set (BCCVertex d)} (hD : D₁ ⊆ D₂) :
    bccBackbendCluster ω₁ β₁ Vhat₁ D₁ ⊆ bccBackbendCluster ω₂ β₂ Vhat₂ D₂ := by
  rintro y ⟨x, hx, π, hπ⟩
  exact ⟨x, hD hx, π, hπ.mono hω hβ hV⟩

theorem bccOriginCluster_mono {d : ℕ} {ω₁ ω₂ : BCCBondConfig d} (hω : ω₁ ≤ ω₂)
    {β₁ β₂ : BackbendSeq} (hβ : β₁ ≤ β₂) {Vhat₁ Vhat₂ : Set (BCCVertex d)} (hV : Vhat₁ ⊆ Vhat₂) :
    bccOriginCluster ω₁ β₁ Vhat₁ ⊆ bccOriginCluster ω₂ β₂ Vhat₂ :=
  bccBackbendCluster_mono hω hβ hV Set.Subset.rfl

/-- Translation invariance of `bccBackbendCluster` when $v_d = 0$: shifting bonds by $v$ maps
$C^\beta_{\widehat{\mathbb{V}} + v}(D + v)(\omega)$ back to
$C^\beta_{\widehat{\mathbb{V}}}(D)(\sigma_v \omega) + v$. -/
theorem bccBackbendCluster_bccBondShift {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat D : Set (BCCVertex d)) {v : BCCVertex d} (hv : bccLastCoord d v = 0) :
    bccBackbendCluster (bccBondShift v ω) β Vhat D =
      (· - v) '' bccBackbendCluster ω β (bccTranslateSet Vhat v) (bccTranslateSet D v) := by
  ext y
  simp only [mem_bccBackbendCluster_iff, Set.mem_image, mem_bccTranslateSet_iff]
  constructor
  · rintro ⟨x, hx, π, hπ_open⟩
    obtain ⟨hback, hopen⟩ := isOpenBackbendPathFromTo_iff.mp hπ_open
    refine ⟨y + v, ⟨x + v, by simpa using hx, π.map (· + v), isOpenBackbendPathFromTo_iff.mpr ⟨?_,
      (isOpenBCCPath_bccBondShift_iff v).mp hopen⟩⟩, add_sub_cancel_right y v⟩
    rw [isBackbendPathFromTo_iff] at hback ⊢
    have hπ : π ≠ [] := (isBCCPath_iff.mp hback.2.1).1
    refine ⟨by simpa [hv] using hback.1, (isBCCPath_map_add_iff v).mpr hback.2.1,
      by simp [List.head?_map, hback.2.2.1], by simp [List.getLast?_map, hback.2.2.2.1],
      fun i hi ↦ ?_⟩
    rw [List.length_map] at hi
    rw [bccRecordLevel_map_add hπ v i, List.getElem_map, map_add, hv, add_zero, add_zero]
    exact hback.2.2.2.2 i hi
  · rintro ⟨_, ⟨x', hx', π', hπ'_open⟩, rfl⟩
    obtain ⟨hback, hopen⟩ := isOpenBackbendPathFromTo_iff.mp hπ'_open
    let π := π'.map (· - v)
    have hback_map : π'.map (· + (-v)) = π := by
      simp [π, sub_eq_add_neg]
    refine ⟨x' - v, hx', π, isOpenBackbendPathFromTo_iff.mpr ⟨?_, ?_⟩⟩
    · rw [isBackbendPathFromTo_iff] at hback ⊢
      have hπ' : π' ≠ [] := (isBCCPath_iff.mp hback.2.1).1
      have hnv : bccLastCoord d (-v) = 0 := by simp [hv]
      have hVhat : bccTranslateSet (bccTranslateSet Vhat v) (-v) = Vhat := by
        ext z; simp [sub_eq_add_neg]
      refine ⟨by simpa [hv] using hback.1, ?_, by simp [π, List.head?_map, hback.2.2.1],
        by simp [π, List.getLast?_map, hback.2.2.2.1], fun i hi ↦ ?_⟩
      · have hp := (isBCCPath_map_add_iff (-v)).mpr hback.2.1
        rwa [hback_map, hVhat] at hp
      · rw [List.length_map] at hi
        have hrec : bccRecordLevel π i = bccRecordLevel π' i := by
          rw [← hback_map, bccRecordLevel_map_add hπ' (-v) i, hnv, add_zero]
        have hget : bccLastCoord d π[i] = bccLastCoord d π'[i] := by
          simp [π, List.getElem_map, hv]
        rw [hrec, hget]
        exact hback.2.2.2.2 i hi
    · rw [isOpenBCCPath_bccBondShift_iff v]
      have hmap : π.map (· + v) = π' := by
        simp [π, List.map_map, Function.comp_def]
      rwa [hmap]

/-- Measurability of the event $\{y \in C^\beta_{\widehat{\mathbb{V}}}(D)(\omega)\}$ for any
$y \in \mathbb{V}$ when $D \subseteq \mathbb{V}$. -/
theorem measurableSet_mem_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (Vhat D : Set (BCCVertex d)) (y : BCCVertex d) :
    MeasurableSet {ω : BCCBondConfig d | y ∈ bccBackbendCluster ω β Vhat D} := by
  have hsub : {ω : BCCBondConfig d | y ∈ bccBackbendCluster ω β Vhat D} =
      ⋃ (x : D) (π : {l : List (BCCVertex d) // IsBackbendPathFromTo β Vhat x.1 y l}),
        ⋂ j : Fin (π.1.length - 1),
          {ω : BCCBondConfig d | ((bccGraph d).bondOpenGraph ω).Adj
            π.1[j.1] π.1[j.1 + 1]} := by
    ext ω
    simp only [mem_bccBackbendCluster_iff, Set.mem_iUnion, Set.mem_iInter,
      isOpenBackbendPathFromTo_iff, isOpenBCCPath_iff]
    constructor
    · rintro ⟨x, hx, π, hback, ⟨_, hchain⟩⟩
      refine ⟨⟨x, hx⟩, ⟨π, hback⟩, fun j ↦ ?_⟩
      have hj : j.1 + 1 < π.length := Nat.add_lt_of_lt_sub j.2
      exact List.IsChain.getElem hchain j.1 hj
    · rintro ⟨⟨x, hx⟩, ⟨π, hback⟩, hadj⟩
      refine ⟨x, hx, π, hback, isBackbend_to_isBCC hback, ?_⟩
      rw [List.isChain_iff_getElem]
      intro i hi
      exact hadj ⟨i, Nat.lt_sub_of_add_lt hi⟩
  rw [hsub]
  refine MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun π ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hadj : (bccGraph d).Adj π.1[j.1] π.1[j.1 + 1]
  · simp only [bondOpenGraph_adj, hadj, exists_true_left]
    exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
  · have hempty : {ω : BCCBondConfig d |
        ((bccGraph d).bondOpenGraph ω).Adj π.1[j.1] π.1[j.1 + 1]} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, bondOpenGraph_adj, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h_adj, _⟩
      exact hadj h_adj
    rw [hempty]
    exact MeasurableSet.empty

/-- Measurability of the infinite cluster event
$\{\omega \mid |C^\beta_{\widehat{\mathbb{V}}}(D)(\omega)| = \infty\}$. -/
theorem measurableSet_infinite_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (Vhat D : Set (BCCVertex d)) :
    MeasurableSet {ω : BCCBondConfig d | (bccBackbendCluster ω β Vhat D).Infinite} :=
  measurableSet_infinite_of_forall_mem (measurableSet_mem_bccBackbendCluster β Vhat D)

/-- Every point-membership event $\{y \in C^\beta_{\widehat{\mathbb{V}}}(D)\}$ is an upper set. -/
theorem isUpperSet_mem_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (Vhat D : Set (BCCVertex d)) (y : BCCVertex d) :
    IsUpperSet {ω : BCCBondConfig d | y ∈ bccBackbendCluster ω β Vhat D} :=
  fun _ _ hle hω ↦ bccBackbendCluster_mono hle le_rfl Set.Subset.rfl Set.Subset.rfl hω

/-- The infinite cluster event $\{|C^\beta_{\widehat{\mathbb{V}}}(D)| = \infty\}$ is an upper
set. -/
theorem isUpperSet_infinite_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (Vhat D : Set (BCCVertex d)) :
    IsUpperSet {ω : BCCBondConfig d | (bccBackbendCluster ω β Vhat D).Infinite} :=
  fun _ _ hle hω ↦
    hω.mono (bccBackbendCluster_mono hle le_rfl Set.Subset.rfl Set.Subset.rfl)

/-- Percolation survival probability
$\theta^\beta_{\widehat{\mathbb{V}}}(p) = \mathbb{P}_p(|C^\beta_{\widehat{\mathbb{V}}}| = \infty)$.
-/
noncomputable def bccTheta (d : ℕ) (β : BackbendSeq) (Vhat : Set (BCCVertex d))
    (p : unitInterval) : ℝ :=
  ((bccGraph d).bondMeasure p).real {ω | (bccOriginCluster ω β Vhat).Infinite}

/-- Definitional expansion of `bccTheta`. -/
theorem bccTheta_def (d : ℕ) (β : BackbendSeq) (Vhat : Set (BCCVertex d)) (p : unitInterval) :
    bccTheta d β Vhat p =
      ((bccGraph d).bondMeasure p).real {ω | (bccOriginCluster ω β Vhat).Infinite} := (rfl)

theorem bccTheta_nonneg (d : ℕ) (β : BackbendSeq) (Vhat : Set (BCCVertex d)) (p : unitInterval) :
    0 ≤ bccTheta d β Vhat p :=
  measureReal_nonneg

theorem bccTheta_le_one (d : ℕ) (β : BackbendSeq) (Vhat : Set (BCCVertex d)) (p : unitInterval) :
    bccTheta d β Vhat p ≤ 1 :=
  measureReal_le_one

theorem bccTheta_mono_prob (d : ℕ) (β : BackbendSeq) (Vhat : Set (BCCVertex d)) :
    Monotone (bccTheta d β Vhat) := by
  intro p q hpq
  rw [bccTheta_def, bccTheta_def, bondMeasure_def]
  exact bernoulliHomMeasure_real_mono_of_isUpperSet hpq
    (isUpperSet_infinite_bccBackbendCluster β Vhat {0})
    (measurableSet_infinite_bccBackbendCluster β Vhat {0})

theorem bccTheta_mono_seq (d : ℕ) {β₁ β₂ : BackbendSeq} (hβ : β₁ ≤ β₂)
    (Vhat : Set (BCCVertex d)) (p : unitInterval) :
    bccTheta d β₁ Vhat p ≤ bccTheta d β₂ Vhat p :=
  measureReal_mono (fun _ hω ↦ hω.mono (bccOriginCluster_mono le_rfl hβ Set.Subset.rfl))
    (measure_ne_top _ _)

theorem bccTheta_mono_set (d : ℕ) (β : BackbendSeq) {Vhat₁ Vhat₂ : Set (BCCVertex d)}
    (hV : Vhat₁ ⊆ Vhat₂) (p : unitInterval) :
    bccTheta d β Vhat₁ p ≤ bccTheta d β Vhat₂ p :=
  measureReal_mono (fun _ hω ↦ hω.mono (bccOriginCluster_mono le_rfl le_rfl hV))
    (measure_ne_top _ _)

@[simp]
theorem bccTheta_zero (d : ℕ) (β : BackbendSeq) (Vhat : Set (BCCVertex d)) :
    bccTheta d β Vhat 0 = 0 := by
  rw [bccTheta_def, bondMeasure_def, bernoulliHomMeasure_zero]
  have h_not_inf : ¬(bccOriginCluster (fun _ ↦ false) β Vhat).Infinite := by
    intro hinf
    obtain ⟨y, hy, hne⟩ := (hinf.sdiff (Set.finite_singleton (0 : BCCVertex d))).nonempty
    obtain ⟨π, hπ⟩ := mem_bccOriginCluster_iff.mp hy
    obtain ⟨hback, hopen⟩ := isOpenBackbendPathFromTo_iff.mp hπ
    have hback' := isBackbendPathFromTo_iff.mp hback
    have hopen' := isOpenBCCPath_iff.mp hopen
    have hlen : 2 ≤ π.length := by
      rcases π with _ | ⟨a, _ | ⟨b, xs⟩⟩
      · exact False.elim ((isBCCPath_iff.mp hback'.2.1).1 rfl)
      · have ha0 : a = 0 := by simpa using hback'.2.2.1
        have hay : a = y := by simpa using hback'.2.2.2.1
        exact False.elim (hne (by simp [hay.symm.trans ha0]))
      · simp
    have hadj := List.IsChain.getElem hopen'.2 0 (by omega)
    simp at hadj
  have hm : MeasurableSet {ω : BCCBondConfig d | (bccOriginCluster ω β Vhat).Infinite} :=
    measurableSet_infinite_bccBackbendCluster β Vhat {0}
  rw [measureReal_def, Measure.dirac_apply' (fun _ ↦ false) hm,
    Set.indicator_of_notMem h_not_inf, ENNReal.toReal_zero]

theorem bccTheta_eq_zero_of_finite (d : ℕ) (β : BackbendSeq) {Vhat : Set (BCCVertex d)}
    (hfin : Vhat.Finite) (p : unitInterval) : bccTheta d β Vhat p = 0 := by
  rw [bccTheta_def]
  have hempty : {ω : BCCBondConfig d | (bccOriginCluster ω β Vhat).Infinite} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω ↦
      hω (hfin.subset (bccBackbendCluster_subset ω β Vhat {0}))
  rw [hempty, measureReal_empty]

/-- Translation invariance of `bccTheta` along $v \in \mathbb{V}$ with $v_d = 0$:
$\mathbb{P}_p(|C^\beta_{\widehat{\mathbb{V}} + v}(\{v\})| = \infty) =
\theta^\beta_{\widehat{\mathbb{V}}}(p)$. -/
theorem bondMeasure_real_infinite_bccBackbendCluster_translate {d : ℕ} (β : BackbendSeq)
    (Vhat : Set (BCCVertex d)) {v : BCCVertex d} (hv : bccLastCoord d v = 0) (p : unitInterval) :
    ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β (bccTranslateSet Vhat v) {v}).Infinite} =
      bccTheta d β Vhat p := by
  have heq : {ω : BCCBondConfig d |
      (bccBackbendCluster ω β (bccTranslateSet Vhat v) {v}).Infinite} =
      bccBondShift v ⁻¹' {ω | (bccOriginCluster ω β Vhat).Infinite} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, bccOriginCluster_def]
    have hcl := bccBackbendCluster_bccBondShift ω β Vhat {0} hv
    rw [bccTranslateSet_singleton, zero_add] at hcl
    change (bccBackbendCluster ω β (bccTranslateSet Vhat v) {v}).Infinite ↔
      (bccBackbendCluster (bccBondShift v ω) β Vhat {0}).Infinite
    rw [hcl]
    exact ⟨fun h ↦ h.image (sub_left_injective.injOn), fun h ↦ h.of_image (· - v)⟩
  have hm : MeasurableSet {ω : BCCBondConfig d | (bccOriginCluster ω β Vhat).Infinite} :=
    measurableSet_infinite_bccBackbendCluster β Vhat {0}
  rw [bccTheta_def, heq, ← map_measureReal_apply (measurable_bccBondShift v) hm,
    map_bccBondShift_bondMeasure]

/-- Critical probability $p^\beta_c(\widehat{\mathbb{V}}) = \sup \{p \in [0, 1] \mid
\theta^\beta_{\widehat{\mathbb{V}}}(p) = 0\}$. -/
noncomputable def bccCritProb (d : ℕ) (β : BackbendSeq) (Vhat : Set (BCCVertex d)) : ℝ :=
  sSup ((Subtype.val : unitInterval → ℝ) '' {p : unitInterval | bccTheta d β Vhat p = 0})

/-- Definitional expansion of `bccCritProb`. -/
theorem bccCritProb_def (d : ℕ) (β : BackbendSeq) (Vhat : Set (BCCVertex d)) :
    bccCritProb d β Vhat =
      sSup ((Subtype.val : unitInterval → ℝ) '' {p : unitInterval | bccTheta d β Vhat p = 0}) :=
  (rfl)

/-- Oriented critical probability $p_c^{\mathrm{op}}(\widehat{\mathbb{V}}) =
p^0_c(\widehat{\mathbb{V}})$. -/
noncomputable def bccOrientedCritProb (d : ℕ) (Vhat : Set (BCCVertex d)) : ℝ :=
  bccCritProb d orientedBackbend Vhat

/-- Definitional expansion of `bccOrientedCritProb`. -/
theorem bccOrientedCritProb_def (d : ℕ) (Vhat : Set (BCCVertex d)) :
    bccOrientedCritProb d Vhat = bccCritProb d orientedBackbend Vhat := (rfl)

/-- Ordinary (unoriented) critical probability $p_c(\widehat{\mathbb{V}}) =
p^\infty_c(\widehat{\mathbb{V}})$. -/
noncomputable def bccOrdinaryCritProb (d : ℕ) (Vhat : Set (BCCVertex d)) : ℝ :=
  bccCritProb d unorientedBackbend Vhat

/-- Definitional expansion of `bccOrdinaryCritProb`. -/
theorem bccOrdinaryCritProb_def (d : ℕ) (Vhat : Set (BCCVertex d)) :
    bccOrdinaryCritProb d Vhat = bccCritProb d unorientedBackbend Vhat := (rfl)

theorem bccCritProb_mem_Icc (d : ℕ) (β : BackbendSeq) (Vhat : Set (BCCVertex d)) :
    bccCritProb d β Vhat ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bccCritProb_def]
  have hne : ((Subtype.val : unitInterval → ℝ) ''
      {p : unitInterval | bccTheta d β Vhat p = 0}).Nonempty :=
    ⟨0, ⟨0, bccTheta_zero d β Vhat, rfl⟩⟩
  have hbdd : BddAbove ((Subtype.val : unitInterval → ℝ) ''
      {p : unitInterval | bccTheta d β Vhat p = 0}) :=
    bddAbove_Icc.mono (Subtype.coe_image_subset _ _)
  exact ⟨le_csSup hbdd ⟨0, bccTheta_zero d β Vhat, rfl⟩,
    csSup_le hne (by rintro _ ⟨q, _, rfl⟩; exact q.2.2)⟩

theorem bccCritProb_nonneg (d : ℕ) (β : BackbendSeq) (Vhat : Set (BCCVertex d)) :
    0 ≤ bccCritProb d β Vhat :=
  (bccCritProb_mem_Icc d β Vhat).1

theorem bccCritProb_le_one (d : ℕ) (β : BackbendSeq) (Vhat : Set (BCCVertex d)) :
    bccCritProb d β Vhat ≤ 1 :=
  (bccCritProb_mem_Icc d β Vhat).2

theorem bccCritProb_anti_seq (d : ℕ) {β₁ β₂ : BackbendSeq} (hβ : β₁ ≤ β₂)
    (Vhat : Set (BCCVertex d)) :
    bccCritProb d β₂ Vhat ≤ bccCritProb d β₁ Vhat := by
  rw [bccCritProb_def, bccCritProb_def]
  refine csSup_le_csSup (bddAbove_Icc.mono (Subtype.coe_image_subset _ _))
    ⟨0, ⟨0, bccTheta_zero d β₂ Vhat, rfl⟩⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, le_antisymm ((bccTheta_mono_seq d hβ Vhat q).trans hq.le)
    (bccTheta_nonneg _ _ _ _), rfl⟩

theorem bccCritProb_anti_set (d : ℕ) (β : BackbendSeq) {Vhat₁ Vhat₂ : Set (BCCVertex d)}
    (hV : Vhat₁ ⊆ Vhat₂) :
    bccCritProb d β Vhat₂ ≤ bccCritProb d β Vhat₁ := by
  rw [bccCritProb_def, bccCritProb_def]
  refine csSup_le_csSup (bddAbove_Icc.mono (Subtype.coe_image_subset _ _))
    ⟨0, ⟨0, bccTheta_zero d β Vhat₂, rfl⟩⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, le_antisymm ((bccTheta_mono_set d β hV q).trans hq.le)
    (bccTheta_nonneg _ _ _ _), rfl⟩

theorem bccOrdinaryCritProb_le_bccCritProb (d : ℕ) (β : BackbendSeq)
    (Vhat : Set (BCCVertex d)) :
    bccOrdinaryCritProb d Vhat ≤ bccCritProb d β Vhat :=
  bccCritProb_anti_seq d (le_unorientedBackbend β) Vhat

theorem bccCritProb_le_bccOrientedCritProb (d : ℕ) (β : BackbendSeq)
    (Vhat : Set (BCCVertex d)) :
    bccCritProb d β Vhat ≤ bccOrientedCritProb d Vhat :=
  bccCritProb_anti_seq d (orientedBackbend_le β) Vhat

theorem bccTheta_eq_zero_of_lt_bccCritProb {d : ℕ} {β : BackbendSeq} {Vhat : Set (BCCVertex d)}
    {p : unitInterval} (hp : (p : ℝ) < bccCritProb d β Vhat) :
    bccTheta d β Vhat p = 0 := by
  have hne : ((Subtype.val : unitInterval → ℝ) ''
      {p : unitInterval | bccTheta d β Vhat p = 0}).Nonempty :=
    ⟨0, ⟨0, bccTheta_zero d β Vhat, rfl⟩⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, hpq⟩ := exists_lt_of_lt_csSup hne hp
  exact le_antisymm ((bccTheta_mono_prob d β Vhat hpq.le).trans hq.le)
    (bccTheta_nonneg _ _ _ _)

theorem bccTheta_pos_of_bccCritProb_lt {d : ℕ} {β : BackbendSeq} {Vhat : Set (BCCVertex d)}
    {p : unitInterval} (hp : bccCritProb d β Vhat < (p : ℝ)) :
    0 < bccTheta d β Vhat p := by
  refine lt_of_le_of_ne (bccTheta_nonneg _ _ _ _) (fun h0 ↦ ?_)
  have hle : (p : ℝ) ≤ bccCritProb d β Vhat := by
    rw [bccCritProb_def]
    exact le_csSup (bddAbove_Icc.mono (Subtype.coe_image_subset _ _)) ⟨p, h0.symm, rfl⟩
  linarith

theorem bccCritProb_le_of_bccTheta_pos {d : ℕ} {β : BackbendSeq} {Vhat : Set (BCCVertex d)}
    {p : unitInterval} (hpos : 0 < bccTheta d β Vhat p) :
    bccCritProb d β Vhat ≤ (p : ℝ) := by
  by_contra! hlt
  exact hpos.ne' (bccTheta_eq_zero_of_lt_bccCritProb hlt)

theorem bccCritProb_eq_one_of_finite (d : ℕ) (β : BackbendSeq) {Vhat : Set (BCCVertex d)}
    (hfin : Vhat.Finite) : bccCritProb d β Vhat = 1 := by
  rw [bccCritProb_def]
  have himg : (Subtype.val : unitInterval → ℝ) '' {p : unitInterval | bccTheta d β Vhat p = 0} =
      Set.Icc (0 : ℝ) 1 :=
    Set.ext fun x ↦ ⟨fun ⟨q, _, hq⟩ ↦ hq ▸ q.2,
      fun hx ↦ ⟨⟨x, hx⟩, bccTheta_eq_zero_of_finite d β hfin ⟨x, hx⟩, rfl⟩⟩
  rw [himg, csSup_Icc zero_le_one]

/-- Infinite open $\beta$-backbend ray $x : \mathbb{N} \to \mathbb{V}$ starting at $x_0 = v$
such that every finite prefix $[x_0, \dots, x_n]$ is an open $\beta$-backbend path in
$\widehat{\mathbb{V}}$. -/
def IsInfOpenBackbendRay {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat : Set (BCCVertex d)) (v : BCCVertex d) (x : ℕ → BCCVertex d) : Prop :=
  x 0 = v ∧ ∀ n : ℕ, IsOpenBackbendPathFromTo ω β Vhat v (x n) (List.ofFn fun i : Fin (n + 1) ↦ x i)

/-- Definitional expansion of `IsInfOpenBackbendRay`. -/
theorem isInfOpenBackbendRay_def {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat : Set (BCCVertex d)) (v : BCCVertex d) (x : ℕ → BCCVertex d) :
    IsInfOpenBackbendRay ω β Vhat v x =
      (x 0 = v ∧
        ∀ n : ℕ, IsOpenBackbendPathFromTo ω β Vhat v (x n) (List.ofFn fun i : Fin (n + 1) ↦ x i)) :=
  (rfl)

@[simp, grind =]
theorem isInfOpenBackbendRay_iff {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {Vhat : Set (BCCVertex d)} {v : BCCVertex d} {x : ℕ → BCCVertex d} :
    IsInfOpenBackbendRay ω β Vhat v x ↔
      x 0 = v ∧
        ∀ n : ℕ, IsOpenBackbendPathFromTo ω β Vhat v (x n) (List.ofFn fun i : Fin (n + 1) ↦ x i) :=
  (Iff.rfl)

theorem IsInfOpenBackbendRay.injective {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {Vhat : Set (BCCVertex d)} {v : BCCVertex d} {x : ℕ → BCCVertex d}
    (h : IsInfOpenBackbendRay ω β Vhat v x) : Function.Injective x := by
  intro i j hij
  let n := max i j
  let g : Fin (n + 1) → BCCVertex d := fun k ↦ x k.1
  let l := List.ofFn g
  have hnodup : l.Nodup :=
    (isBCCPath_iff.mp (isBackbend_to_isBCC (isOpenBackbend_left (h.2 n)))).2.1
  have hi : i < l.length := by simp [l, n]
  have hj : j < l.length := by simp [l, n]
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have hget : l[i]'hi = l[j]'hj := by
    have hli : l[i]'hi = x i := List.getElem_ofFn (by simpa [l] using hi)
    have hlj : l[j]'hj = x j := List.getElem_ofFn (by simpa [l] using hj)
    rw [hli, hlj, hij]
  exact congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ hget)

/-- **Kőnig ray equivalence for open $\beta$-backbend clusters**: for any finite seed set
$D \subseteq \mathbb{V}$, the cluster $C^\beta_{\widehat{\mathbb{V}}}(D)(\omega)$ is infinite
if and only if there exist a seed $v \in D$ and an infinite open $\beta$-backbend ray from $v$ in
$\widehat{\mathbb{V}}$. -/
theorem infinite_bccBackbendCluster_iff_exists_ray {d : ℕ} {ω : BCCBondConfig d}
    {β : BackbendSeq} {Vhat D : Set (BCCVertex d)} (hD : D.Finite) :
    (bccBackbendCluster ω β Vhat D).Infinite ↔
      ∃ v ∈ D, ∃ x : ℕ → BCCVertex d, IsInfOpenBackbendRay ω β Vhat v x := by
  classical
  constructor
  · intro hinf
    have hex_v : ∃ v ∈ D,
        {y : BCCVertex d | ∃ π : List (BCCVertex d),
          IsOpenBackbendPathFromTo ω β Vhat v y π}.Infinite := by
      have hsub : bccBackbendCluster ω β Vhat D ⊆
          ⋃ v ∈ hD.toFinset,
            {y : BCCVertex d | ∃ π : List (BCCVertex d),
              IsOpenBackbendPathFromTo ω β Vhat v y π} := by
        rintro y ⟨v, hv, π, hπ⟩
        exact Set.mem_biUnion ((Set.Finite.mem_toFinset _).mpr hv) ⟨π, hπ⟩
      by_contra! hall
      have hfin_uni : (⋃ v ∈ hD.toFinset,
          {y : BCCVertex d |
            ∃ π : List (BCCVertex d), IsOpenBackbendPathFromTo ω β Vhat v y π}).Finite :=
        hD.toFinset.finite_toSet.biUnion fun v hv ↦
          Set.not_infinite.mp (by simpa using hall v ((Set.Finite.mem_toFinset _).mp hv))
      exact hinf (hfin_uni.subset hsub)
    obtain ⟨v, hv, hv_inf⟩ := hex_v
    refine ⟨v, hv, ?_⟩
    let α (n : ℕ) : Type :=
      {π : List (BCCVertex d) // π.length = n + 1 ∧
        ∃ y, IsOpenBackbendPathFromTo ω β Vhat v y π}
    have hpath_box : ∀ {π : List (BCCVertex d)} {y : BCCVertex d},
        IsOpenBackbendPathFromTo ω β Vhat v y π →
        ∀ z ∈ π, z ∈ bccFinBox (fun i ↦ v.1 i - (π.length : ℤ))
          (fun i ↦ v.1 i + (π.length : ℤ)) := by
      intro π y hπ z hz
      rw [mem_bccFinBox_iff]
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      have hdiff : ∀ (m : ℕ) (hm : m < π.length) (i : Fin d),
          |π[m].1 i - v.1 i| ≤ (m : ℤ) := by
        intro m
        induction m with
        | zero =>
          intro hm i
          have h0 : π[0] = v := by
            cases π with
            | nil => simp at hm
            | cons a xs =>
              have ha : a = v := by simpa using isBackbend_head (isOpenBackbend_left hπ)
              simpa using ha
          rw [h0]; simp
        | succ m ih =>
          intro hm i
          have hm' : m < π.length := Nat.lt_of_succ_lt hm
          have ih' := ih hm' i
          have hchain := (isBCCPath_iff.mp (isBackbend_to_isBCC (isOpenBackbend_left hπ))).2.2.2
          have hadj : (bccGraph d).Adj π[m] π[m + 1] := List.IsChain.getElem hchain m hm
          have hstep : |π[m + 1].1 i - π[m].1 i| = 1 := by
            rw [abs_sub_comm]; exact (bccGraph_adj.mp hadj).2 i
          have htri : |π[m + 1].1 i - v.1 i| ≤
              |π[m + 1].1 i - π[m].1 i| + |π[m].1 i - v.1 i| := by
            have := abs_add_le (π[m + 1].1 i - π[m].1 i) (π[m].1 i - v.1 i)
            simpa [sub_add_sub_cancel] using this
          omega
      intro i
      have hdk := hdiff k hk i
      have hk_le : (k : ℤ) ≤ (π.length : ℤ) := by exact_mod_cast hk.le
      have habs : |π[k].1 i - v.1 i| ≤ (π.length : ℤ) := hdk.trans hk_le
      have hle := abs_le.mp habs
      exact ⟨by omega, by omega⟩
    have hα_nonempty : ∀ n : ℕ, Nonempty (α n) := by
      intro n
      have hlen_gt : ∃ y, ∃ π : List (BCCVertex d),
          IsOpenBackbendPathFromTo ω β Vhat v y π ∧ n + 1 ≤ π.length := by
        by_contra! hle
        have hsub : {y : BCCVertex d | ∃ π : List (BCCVertex d),
            IsOpenBackbendPathFromTo ω β Vhat v y π} ⊆
            ↑(bccFinBox (fun i ↦ v.1 i - ((n + 1 : ℕ) : ℤ))
              (fun i ↦ v.1 i + ((n + 1 : ℕ) : ℤ))) := by
          rintro y ⟨π, hπ⟩
          have hy_mem : y ∈ π := List.mem_of_getLast? (isBackbend_getLast (isOpenBackbend_left hπ))
          have hbox := hpath_box hπ y hy_mem
          have hlen : π.length ≤ n + 1 := Nat.le_of_lt (hle y π hπ)
          rw [Finset.mem_coe, mem_bccFinBox_iff]
          rw [mem_bccFinBox_iff] at hbox
          intro i
          have hi := hbox i
          have hcast : (π.length : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hlen
          exact ⟨by omega, by omega⟩
        exact hv_inf ((Finset.finite_toSet _).subset hsub)
      obtain ⟨y, π, hπ, hlen⟩ := hlen_gt
      let π' := π.take (n + 1)
      have hne' : π' ≠ [] := by
        intro hnil
        have hlen0 : π'.length = 0 := by simp [hnil]
        rw [List.length_take, Nat.min_eq_left hlen] at hlen0
        omega
      have hpre' : π' <+: π := List.take_prefix (n + 1) π
      let z := π'.getLast hne'
      have hlast' : π'.getLast? = some z := List.getLast?_eq_some_getLast hne'
      exact ⟨⟨π', by rw [List.length_take, Nat.min_eq_left hlen],
        z, hπ.of_isPrefix hne' hpre' hlast'⟩⟩
    have hα_finite : ∀ n : ℕ, Finite (α n) := by
      intro n
      let box := bccFinBox (fun i ↦ v.1 i - ((n + 1 : ℕ) : ℤ))
        (fun i ↦ v.1 i + ((n + 1 : ℕ) : ℤ))
      let embed : α n → (Fin (n + 1) → box) := fun p j ↦
        ⟨p.1[j.1]'(by rw [p.2.1]; exact j.2), by
          obtain ⟨y, hy⟩ := p.2.2
          have hmem : p.1[j.1]'(by rw [p.2.1]; exact j.2) ∈ p.1 := List.getElem_mem _
          have hbox := hpath_box hy _ hmem
          rw [mem_bccFinBox_iff] at hbox ⊢
          intro i
          have hi := hbox i
          have hlen_eq : (p.1.length : ℤ) = ((n + 1 : ℕ) : ℤ) := by exact_mod_cast p.2.1
          exact ⟨by omega, by omega⟩⟩
      have hinj : Function.Injective embed := by
        intro p q hpq
        apply Subtype.ext
        refine List.ext_getElem (p.2.1.trans q.2.1.symm) fun j hj1 hj2 ↦ ?_
        have hj' : j < n + 1 := p.2.1 ▸ hj1
        have hfun := congrArg (fun f : Fin (n + 1) → box ↦ (f ⟨j, hj'⟩).1) hpq
        exact hfun
      exact Finite.of_injective embed hinj
    let proj : ∀ {i j : ℕ}, i ≤ j → α j → α i := fun {i j} hij p ↦
      ⟨p.1.take (i + 1), by
        rw [List.length_take, p.2.1]
        exact Nat.min_eq_left (Nat.add_le_add_right hij 1), by
        obtain ⟨y, hy⟩ := p.2.2
        have hlen : i + 1 ≤ p.1.length := by rw [p.2.1]; omega
        have hne : p.1.take (i + 1) ≠ [] := by
          intro hnil
          have h0 : (p.1.take (i + 1)).length = 0 := by simp [hnil]
          rw [List.length_take, Nat.min_eq_left hlen] at h0
          omega
        exact ⟨_, hy.of_isPrefix hne (List.take_prefix _ _) (List.getLast?_eq_some_getLast hne)⟩⟩
    obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := α) proj
      (fun {i} a ↦ Subtype.ext (by
        have ha : a.1.length ≤ i + 1 := by rw [a.2.1]
        simpa [proj] using List.take_of_length_le ha))
      (fun {i j k} hij hjk a ↦ Subtype.ext (by
        simp only [proj, List.take_take]
        congr 1
        omega))
      (fun i _ ↦ Set.toFinite _)
    let x : ℕ → BCCVertex d := fun n ↦ (f n).1[n]'(by rw [(f n).2.1]; omega)
    refine ⟨x, ?_, fun n ↦ ?_⟩
    · have h0 := (f 0).2.2
      obtain ⟨y0, hy0⟩ := h0
      have hhead : (f 0).1.head? = some v := isBackbend_head (isOpenBackbend_left hy0)
      have hlen0 : (f 0).1.length = 1 := (f 0).2.1
      rcases hlist : (f 0).1 with _ | ⟨a, xs⟩
      · simp [hlist] at hlen0
      · have hxs : xs = [] := by
          rw [hlist, List.length_cons] at hlen0
          exact List.length_eq_zero_iff.mp (by omega)
        subst hxs
        simp only [hlist, List.head?_cons, Option.some.injEq] at hhead
        simpa [x, hlist] using hhead
    · have hfn_eq : (List.ofFn fun i : Fin (n + 1) ↦ x i) = (f n).1 := by
        refine List.ext_getElem (by simp [(f n).2.1]) fun i hi1 hi2 ↦ ?_
        have hi_lt : i < n + 1 := by simpa using hi1
        have hproj_eq : (f i).1 = (f n).1.take (i + 1) :=
          (congrArg Subtype.val (hf (Nat.le_of_lt_succ hi_lt))).symm
        simp only [List.getElem_ofFn, x]
        have h1 : i < (f i).1.length := by rw [(f i).2.1]; omega
        have h2 : i < ((f n).1.take (i + 1)).length := by
          rw [List.length_take, (f n).2.1]; omega
        have hget_take : (f i).1[i]'h1 = ((f n).1.take (i + 1))[i]'h2 := by
          congr 1
        rw [hget_take, List.getElem_take]
      rw [hfn_eq]
      obtain ⟨y, hy⟩ := (f n).2.2
      have hlast_eq : y = x n := by
        have hl := isBackbend_getLast (isOpenBackbend_left hy)
        have hne : (f n).1 ≠ [] :=
          (isBCCPath_iff.mp (isBackbend_to_isBCC (isOpenBackbend_left hy))).1
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl
        rw [← hl, List.getLast_eq_getElem]
        congr 1
        simp [(f n).2.1]
      exact hlast_eq ▸ hy
  · rintro ⟨v, hv, x, hray⟩
    have hsub : Set.range x ⊆ bccBackbendCluster ω β Vhat D := by
      rintro _ ⟨n, rfl⟩
      exact ⟨v, hv, List.ofFn fun i : Fin (n + 1) ↦ x i, hray.2 n⟩
    exact Set.Infinite.mono hsub (Set.infinite_range_of_injective hray.injective)

theorem infinite_bccOriginCluster_iff_exists_ray {d : ℕ} {ω : BCCBondConfig d}
    {β : BackbendSeq} {Vhat : Set (BCCVertex d)} :
    (bccOriginCluster ω β Vhat).Infinite ↔
      ∃ x : ℕ → BCCVertex d, IsInfOpenBackbendRay ω β Vhat 0 x := by
  rw [bccOriginCluster_def, infinite_bccBackbendCluster_iff_exists_ray (Set.finite_singleton 0)]
  simp

end ClustersAndCriticalProb

/-! ### 2. Supercritical Survival $p^\beta_c(\mathbb{H}) < 1$ for $d \ge 2$ -/

section HalfSpaceSupercritical

private def quadToBCCVertex {d : ℕ} (hd : 2 ≤ d) (u : ℕ × ℕ) : BCCVertex d :=
  bccTwoToDimEmbedding hd
    (intLatticeTwoIsoBCC (fun i ↦ if i.1 = 0 then (u.1 : ℤ) else (u.2 : ℤ)))

private lemma quadToBCCVertex_inj {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (quadToBCCVertex hd) := by
  intro u v huv
  have h1 := (bccTwoToDimEmbedding hd).injective huv
  have h2 := intLatticeTwoIsoBCC.injective h1
  ext
  · have h0 := congrFun h2 0
    simpa using h0
  · have h1' := congrFun h2 1
    simpa using h1'

private lemma quadToBCCVertex_zero {d : ℕ} (hd : 2 ≤ d) :
    quadToBCCVertex hd (0, 0) = 0 := by
  have h0 : (fun i : Fin 2 ↦ if i.1 = 0 then ((0 : ℕ) : ℤ) else ((0 : ℕ) : ℤ)) = 0 := by
    ext i; fin_cases i <;> rfl
  rw [quadToBCCVertex, h0, intLatticeTwoIsoBCC_zero, bccTwoToDimEmbedding_zero]

private lemma bccLastCoord_quadToBCCVertex {d : ℕ} (hd : 2 ≤ d) (u : ℕ × ℕ) :
    bccLastCoord d (quadToBCCVertex hd u) = (u.1 : ℤ) + (u.2 : ℤ) := by
  rw [quadToBCCVertex, bccLastCoord_bccTwoToDimEmbedding, bccLastCoord_intLatticeTwoIsoBCC]
  rfl

private lemma quadToBCCVertex_mem_halfSlab {d : ℕ} (hd : 2 ≤ d) (u : ℕ × ℕ) :
    quadToBCCVertex hd u ∈ bccHalfSlab d 2 1 := by
  refine bccTwoToDimEmbedding_mem_bccHalfSlab hd ?_
  rw [mem_bccHalfSpace_iff, bccLastCoord_intLatticeTwoIsoBCC]
  dsimp
  omega

private lemma quadToBCCVertex_adj {d : ℕ} (hd : 2 ≤ d) {u v : ℕ × ℕ}
    (hstep : OrientedQuadStep u v) :
    (bccGraph d).Adj (quadToBCCVertex hd u) (quadToBCCVertex hd v) := by
  refine (bccTwoToDimEmbedding hd).map_rel_iff.mpr (intLatticeTwoIsoBCC.map_rel_iff.mpr ?_)
  rw [intLatticeGraph_adj, Fin.sum_univ_two]
  rcases hstep with rfl | rfl <;> simp

private noncomputable def bccEdgePairOfQuad {d : ℕ} (hd : 2 ≤ d) (u : ℕ × ℕ) :
    (bccGraph d).edgeSet × (bccGraph d).edgeSet :=
  (⟨s(quadToBCCVertex hd u, quadToBCCVertex hd (u.1 + 1, u.2)),
      quadToBCCVertex_adj hd (.inl rfl)⟩,
   ⟨s(quadToBCCVertex hd u, quadToBCCVertex hd (u.1, u.2 + 1)),
      quadToBCCVertex_adj hd (.inr rfl)⟩)

private lemma bccEdgePairOfQuad_fst_ne_snd {d : ℕ} (hd : 2 ≤ d) (u : ℕ × ℕ) :
    (bccEdgePairOfQuad hd u).1 ≠ (bccEdgePairOfQuad hd u).2 := by
  intro h
  have hs := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp hs with ⟨_, huv⟩ | ⟨h1, _⟩
  · have hpair : (u.1 + 1, u.2) = (u.1, u.2 + 1) := quadToBCCVertex_inj hd huv
    have h1 := congrArg Prod.fst hpair
    dsimp at h1
    omega
  · have hpair : u = (u.1, u.2 + 1) := quadToBCCVertex_inj hd h1
    have h1' := congrArg Prod.snd hpair
    dsimp at h1'
    omega

private lemma bccEdgePairOfQuad_eq_pair_unique {d : ℕ} (hd : 2 ≤ d) {u₁ v₁ u₂ v₂ : ℕ × ℕ}
    (h₁ : OrientedQuadStep u₁ v₁) (h₂ : OrientedQuadStep u₂ v₂)
    (heq : s(quadToBCCVertex hd u₁, quadToBCCVertex hd v₁) =
      s(quadToBCCVertex hd u₂, quadToBCCVertex hd v₂)) : u₁ = u₂ := by
  rcases Sym2.eq_iff.mp heq with ⟨hu, _⟩ | ⟨h12, h21⟩
  · exact quadToBCCVertex_inj hd hu
  · have hu1 := quadToBCCVertex_inj hd h12
    have hu2 := quadToBCCVertex_inj hd h21
    have hadd1 := h₁.add_eq
    have hadd2 := h₂.add_eq
    have hs1 : u₁.1 + u₁.2 = v₂.1 + v₂.2 := by rw [hu1]
    have hs2 : v₁.1 + v₁.2 = u₂.1 + u₂.2 := by rw [hu2]
    omega

private lemma bccEdgePairOfQuad_disjoint {d : ℕ} (hd : 2 ≤ d) :
    ∀ u v : ℕ × ℕ, u ≠ v →
      (bccEdgePairOfQuad hd u).1 ≠ (bccEdgePairOfQuad hd v).1 ∧
      (bccEdgePairOfQuad hd u).1 ≠ (bccEdgePairOfQuad hd v).2 ∧
      (bccEdgePairOfQuad hd u).2 ≠ (bccEdgePairOfQuad hd v).1 ∧
      (bccEdgePairOfQuad hd u).2 ≠ (bccEdgePairOfQuad hd v).2 := by
  intro u v huv
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> apply huv
  · exact bccEdgePairOfQuad_eq_pair_unique hd (.inl rfl) (.inl rfl) (congrArg Subtype.val h)
  · exact bccEdgePairOfQuad_eq_pair_unique hd (.inl rfl) (.inr rfl) (congrArg Subtype.val h)
  · exact bccEdgePairOfQuad_eq_pair_unique hd (.inr rfl) (.inl rfl) (congrArg Subtype.val h)
  · exact bccEdgePairOfQuad_eq_pair_unique hd (.inr rfl) (.inr rfl) (congrArg Subtype.val h)

private noncomputable def bccSiteToBondQuad {d : ℕ} (hd : 2 ≤ d)
    (ω : BCCBondConfig d) (u : ℕ × ℕ) : Bool :=
  ω (bccEdgePairOfQuad hd u).1 && ω (bccEdgePairOfQuad hd u).2

private lemma measurable_bccSiteToBondQuad {d : ℕ} (hd : 2 ≤ d) :
    Measurable (bccSiteToBondQuad hd) := by
  refine Measurable.of_eval fun u ↦ ?_
  exact (measurable_of_countable (fun ab : Bool × Bool ↦ ab.1 && ab.2)).comp
    (Measurable.prodMk (measurable_pi_apply (bccEdgePairOfQuad hd u).1)
      (measurable_pi_apply (bccEdgePairOfQuad hd u).2))

/-- For $d \ge 2$ and any backbend sequence $\beta$, the half-slab critical probability satisfies
$p^\beta_c(\mathbb{Q}_1^2) < 1$. -/
theorem bccCritProb_halfSlab_two_one_lt_one {d : ℕ} (hd : 2 ≤ d) (β : BackbendSeq) :
    bccCritProb d β (bccHalfSlab d 2 1) < 1 := by
  let q : unitInterval := ⟨1023 / 1024, by constructor <;> norm_num⟩
  have hq_pos : 0 < orientedTheta q := orientedTheta_pos_of_le (by norm_num [q])
  let p : unitInterval := ⟨2047 / 2048, by constructor <;> norm_num⟩
  have hp_lt1 : (p : ℝ) < 1 := by norm_num [p]
  have hp_sq : (q : ℝ) ≤ (p : ℝ) ^ 2 := by norm_num [q, p]
  let r : unitInterval := ⟨(p : ℝ) ^ 2,
    sq_nonneg (p : ℝ), by nlinarith [p.2.1, p.2.2]⟩
  have hqr : q ≤ r := Subtype.mk_le_mk.mpr hp_sq
  have hr_pos : 0 < orientedTheta r := hq_pos.trans_le (orientedTheta_mono hqr)
  have h_law : ((bccGraph d).bondMeasure p).map (bccSiteToBondQuad hd) =
      orientedQuadMeasure r := by
    let μ := (bccGraph d).bondMeasure p
    have hind_all : iIndepFun (fun e (ω : BCCBondConfig d) ↦ ω e) μ := by
      dsimp only [μ]
      rw [bondMeasure_def, bernoulliHomMeasure_def]
      exact iIndepFun_eval_bernoulliProdMeasure _
    let f : ℕ × ℕ → BCCBondConfig d → Bool := fun u ω ↦ bccSiteToBondQuad hd ω u
    have hf_meas : ∀ u : ℕ × ℕ, Measurable (f u) := fun u ↦
      (measurable_of_countable (fun ab : Bool × Bool ↦ ab.1 && ab.2)).comp
        (Measurable.prodMk (measurable_pi_apply (bccEdgePairOfQuad hd u).1)
          (measurable_pi_apply (bccEdgePairOfQuad hd u).2))
    have hf_indep : iIndepFun f μ := by
      let S : ℕ × ℕ → Set (bccGraph d).edgeSet :=
        fun u ↦ {(bccEdgePairOfQuad hd u).1, (bccEdgePairOfQuad hd u).2}
      have hS_disj : Pairwise fun u v ↦ Disjoint (S u) (S v) := by
        intro u v huv
        have hdisj := bccEdgePairOfQuad_disjoint hd u v huv
        simp only [S, Set.disjoint_insert_left, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.disjoint_singleton_left, not_or]
        exact ⟨⟨hdisj.1, hdisj.2.1⟩, ⟨hdisj.2.2.1, hdisj.2.2.2⟩⟩
      let Z : (bccGraph d).edgeSet → BCCBondConfig d → Bool := fun e ω ↦ ω e
      have hf_meas_block : ∀ u, Measurable[TauCeti.Probability.blockSigma Z (S u)] (f u) := by
        intro u
        have hm1 : Measurable[TauCeti.Probability.blockSigma Z (S u)]
            (Z (bccEdgePairOfQuad hd u).1) :=
          TauCeti.Probability.measurable_blockSigma_of_mem (by simp [S])
        have hm2 : Measurable[TauCeti.Probability.blockSigma Z (S u)]
            (Z (bccEdgePairOfQuad hd u).2) :=
          TauCeti.Probability.measurable_blockSigma_of_mem (by simp [S])
        exact @Measurable.comp _ _ _ (TauCeti.Probability.blockSigma Z (S u)) _ _
          (fun ab : Bool × Bool ↦ ab.1 && ab.2) (fun ω ↦ (Z _ ω, Z _ ω))
          (measurable_of_countable _) (hm1.prodMk hm2)
      rw [iIndepFun_iff_iIndep]
      have hind_blocks : iIndep (fun u ↦ TauCeti.Probability.blockSigma Z (S u)) μ := by
        rw [iIndep_iff]
        intro J f' hf'
        induction J using Finset.induction with
        | empty => simp [μ]
        | insert u J hu ih =>
          rw [Finset.set_biInter_insert, Finset.prod_insert hu]
          have hdisj_uni : Disjoint (S u) (⋃ v ∈ J, S v) := by
            simp only [Set.disjoint_iUnion_right]
            intro v hv
            exact hS_disj (ne_of_mem_of_not_mem hv hu).symm
          have hJ_meas : ∀ v ∈ J, MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ w ∈ J, S w)]
              (f' v) := fun v hv ↦
            TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hv) _
              (hf' v (Finset.mem_insert_of_mem hv))
          have hJ_inter_meas :
              MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ w ∈ J, S w)]
                (⋂ v ∈ J, f' v) :=
            MeasurableSet.biInter J.countable_toSet hJ_meas
          have hind_pair_sets :
              Indep (TauCeti.Probability.blockSigma Z (S u))
                (TauCeti.Probability.blockSigma Z (⋃ w ∈ J, S w)) μ :=
            TauCeti.Probability.indep_blockSigma_of_disjoint hind_all
              (fun e ↦ measurable_pi_apply e) hdisj_uni
          have hset_ind := hind_pair_sets.indepSet_of_measurableSet
            (hf' u (Finset.mem_insert_self u J)) hJ_inter_meas
          rw [hset_ind.measure_inter_eq_mul, ih (fun v hv ↦ hf' v (Finset.mem_insert_of_mem hv))]
      exact iIndep_of_iIndep_of_le hind_blocks fun u ↦ (hf_meas_block u).comap_le
    rw [show (bccSiteToBondQuad hd) = fun ω u ↦ f u ω from rfl,
      hf_indep.map_fun_eq_infinitePi_map hf_meas,
      orientedQuadMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def]
    congr 1
    funext u
    refine Measure.ext fun B _ ↦ ?_
    classical
    have hind_pair : IndepFun (fun ω : BCCBondConfig d ↦ ω (bccEdgePairOfQuad hd u).1)
        (fun ω : BCCBondConfig d ↦ ω (bccEdgePairOfQuad hd u).2) μ :=
      hind_all.indepFun (bccEdgePairOfQuad_fst_ne_snd hd u)
    have hmap_pair : μ.map (fun ω : BCCBondConfig d ↦
        (ω (bccEdgePairOfQuad hd u).1, ω (bccEdgePairOfQuad hd u).2)) =
        (bernoulliMeasure true false p).prod (bernoulliMeasure true false p) := by
      rw [hind_pair.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
        (measurable_pi_apply _).aemeasurable]
      have hmap_eval : ∀ e : (bccGraph d).edgeSet,
          μ.map (fun ω : BCCBondConfig d ↦ ω e) = bernoulliMeasure true false p := by
        intro e
        rw [show μ = bernoulliProdMeasure (fun _ ↦ p) by rfl, map_eval_bernoulliProdMeasure]
      rw [hmap_eval _, hmap_eval _]
    have h_single : ∀ b : Bool,
        μ.map (f u) {b} = bernoulliMeasure true false r {b} := by
      intro b
      have hpair_meas : Measurable (fun ω : BCCBondConfig d ↦
          (ω (bccEdgePairOfQuad hd u).1, ω (bccEdgePairOfQuad hd u).2)) :=
        (measurable_pi_apply (bccEdgePairOfQuad hd u).1).prodMk
          (measurable_pi_apply (bccEdgePairOfQuad hd u).2)
      rw [Measure.map_apply (hf_meas u) (measurableSet_singleton b),
        show f u ⁻¹' {b} = (fun ω : BCCBondConfig d ↦
          (ω (bccEdgePairOfQuad hd u).1, ω (bccEdgePairOfQuad hd u).2)) ⁻¹'
            {ab : Bool × Bool | (ab.1 && ab.2) = b} from rfl,
        ← Measure.map_apply hpair_meas (MeasurableSet.of_discrete), hmap_pair]
      cases b
      · have hset : {ab : Bool × Bool | (ab.1 && ab.2) = false} =
            (({true} : Set Bool) ×ˢ ({true} : Set Bool))ᶜ := by
          ext ⟨a, b⟩; cases a <;> cases b <;> simp
        rw [hset, measure_compl ((MeasurableSet.singleton _).prod (MeasurableSet.singleton _))
          (measure_ne_top _ _), measure_univ, Measure.prod_prod]
        have hp_true : bernoulliMeasure true false p {true} = (toNNReal p : ℝ≥0∞) :=
          bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
        have hr_false : bernoulliMeasure true false r {false} = (toNNReal (σ r) : ℝ≥0∞) :=
          bernoulliMeasure_apply_of_notMem_of_mem r (measurableSet_singleton false) (by simp) rfl
        rw [hp_true, hr_false]
        refine (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp ?_
        rw [ENNReal.toReal_sub_of_le (by
          have hle1 : (toNNReal p : ℝ≥0∞) ≤ 1 := by exact_mod_cast p.2.2
          simpa using mul_le_mul' hle1 hle1) (by simp),
          ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_toNNReal,
          ENNReal.coe_toReal, coe_toNNReal, coe_symm_eq]
        simp [r, sq]
      · have hset : {ab : Bool × Bool | (ab.1 && ab.2) = true} =
            ({true} : Set Bool) ×ˢ ({true} : Set Bool) := by
          ext ⟨a, b⟩; cases a <;> cases b <;> simp
        rw [hset, Measure.prod_prod]
        have hp_true : bernoulliMeasure true false p {true} = (toNNReal p : ℝ≥0∞) :=
          bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
        have hr_true : bernoulliMeasure true false r {true} = (toNNReal r : ℝ≥0∞) :=
          bernoulliMeasure_apply_of_mem_of_notMem r (measurableSet_singleton true) rfl (by simp)
        rw [hp_true, hr_true]
        refine (ENNReal.toReal_eq_toReal_iff'
          (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)).mp ?_
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, coe_toNNReal, coe_toNNReal]
        simp [r, sq]
    by_cases htB : true ∈ B <;> by_cases hfB : false ∈ B
    · have hB_eq : B = {true} ∪ {false} := by ext b; cases b <;> simp [htB, hfB]
      rw [hB_eq, measure_union (by simp) (measurableSet_singleton _),
        measure_union (by simp) (measurableSet_singleton _), h_single true, h_single false]
    · have hB_eq : B = {true} := by ext b; cases b <;> simp [htB, hfB]
      rw [hB_eq, h_single true]
    · have hB_eq : B = {false} := by ext b; cases b <;> simp [htB, hfB]
      rw [hB_eq, h_single false]
    · have hB_eq : B = ∅ := by ext b; cases b <;> simp [htB, hfB]
      rw [hB_eq, measure_empty, measure_empty]
  have hsub : bccSiteToBondQuad hd ⁻¹' orientedInfEvent ⊆
      {ω : BCCBondConfig d | (bccOriginCluster ω β (bccHalfSlab d 2 1)).Infinite} := by
    intro ω hω
    have hinf_quad : (orientedWetCluster (bccSiteToBondQuad hd ω)).Infinite := hω
    have himg : (quadToBCCVertex hd '' orientedWetCluster (bccSiteToBondQuad hd ω)).Infinite :=
      hinf_quad.image (quadToBCCVertex_inj hd).injOn
    refine himg.mono ?_
    rintro _ ⟨v, hvW, rfl⟩
    rw [mem_bccOriginCluster_iff]
    obtain ⟨l, h0, hl, hchain, hlast⟩ := (hasOpenOrientedPath_iff_exists_chain _ _ _).mp hvW
    let π := ((0, 0) :: l).map (quadToBCCVertex hd)
    have hinc : ∀ (k : ℕ) (hk : k < ((0, 0) :: l).length),
        (((0, 0) :: l)[k]).1 + (((0, 0) :: l)[k]).2 = k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hk' : k < ((0, 0) :: l).length := Nat.lt_of_succ_lt hk
        have hstep := List.IsChain.getElem hchain k hk
        have ihk := ih hk'
        rcases hstep with h1 | h2
        · rw [h1]; omega
        · rw [h2]; omega
    have hnd : ((0, 0) :: l).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      have hij' : ((0, 0) :: l)[i.1] = ((0, 0) :: l)[j.1] := hij
      have hi := hinc i.1 i.2
      have hj := hinc j.1 j.2
      rw [hij'] at hi
      ext
      omega
    refine ⟨π, isOpenBackbendPathFromTo_iff.mpr ⟨?_, ?_⟩⟩
    · refine isBackbendPathFromTo_iff.mpr
        ⟨by simp, isBCCPath_iff.mpr ⟨by simp [π], hnd.map (quadToBCCVertex_inj hd), ?_, ?_⟩,
          ?_, ?_, fun i hi ↦ ?_⟩
      · simp only [π, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        intro u _
        exact quadToBCCVertex_mem_halfSlab hd u
      · rw [List.isChain_map]
        exact hchain.imp fun a b hab ↦ quadToBCCVertex_adj hd hab
      · simp [π, quadToBCCVertex_zero]
      · simp only [π, List.getLast?_map]
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil (0, 0) l), Option.map_some, hlast]
      · rw [List.length_map] at hi
        have hrec_eq : bccRecordLevel π i = (i : ℤ) := by
          refine le_antisymm ((bccRecordLevel_le_iff (by simp [π])).mpr fun j hj hji ↦ ?_)
            ((le_bccRecordLevel_iff (by simp [π])).mpr ⟨i, by simpa [π] using hi, le_rfl, ?_⟩)
          · rw [List.length_map] at hj
            rw [List.getElem_map, bccLastCoord_quadToBCCVertex]
            have hj_eq := hinc j hj
            omega
          · rw [List.getElem_map, bccLastCoord_quadToBCCVertex]
            have hi_eq := hinc i hi
            omega
        have hget_eq : bccLastCoord d π[i] = (i : ℤ) := by
          rw [List.getElem_map, bccLastCoord_quadToBCCVertex]
          have hi_eq := hinc i hi
          omega
        rw [hrec_eq, hget_eq, sub_self]
        change ((0 : ℕ) : ℕ∞) ≤ _
        exact bot_le
    · have hopen_chain :
          ((0, 0) :: l).IsChain
            (fun a b ↦ ((bccGraph d).bondOpenGraph ω).Adj
              (quadToBCCVertex hd a) (quadToBCCVertex hd b)) := by
        have hopen_all : ∀ a ∈ (0, 0) :: l, bccSiteToBondQuad hd ω a = true := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hal
          · exact h0
          · exact hl a hal
        rw [List.isChain_iff_getElem]
        intro i hi
        have hstep := List.IsChain.getElem hchain i hi
        have ha_mem : ((0, 0) :: l)[i] ∈ (0, 0) :: l := List.getElem_mem _
        have ha_open := hopen_all _ ha_mem
        simp only [bccSiteToBondQuad, Bool.and_eq_true] at ha_open
        rw [bondOpenGraph_adj]
        refine ⟨quadToBCCVertex_adj hd hstep, ?_⟩
        rcases hstep with hb | hb
        · have h_eq : (⟨s(quadToBCCVertex hd ((0, 0) :: l)[i],
              quadToBCCVertex hd ((0, 0) :: l)[i + 1]),
              (bccGraph d).mem_edgeSet.mpr (quadToBCCVertex_adj hd (.inl hb))⟩ :
              (bccGraph d).edgeSet) =
              (bccEdgePairOfQuad hd ((0, 0) :: l)[i]).1 := by
            ext1; simp [bccEdgePairOfQuad, hb]
          rw [h_eq]
          exact ha_open.1
        · have h_eq : (⟨s(quadToBCCVertex hd ((0, 0) :: l)[i],
              quadToBCCVertex hd ((0, 0) :: l)[i + 1]),
              (bccGraph d).mem_edgeSet.mpr (quadToBCCVertex_adj hd (.inr hb))⟩ :
              (bccGraph d).edgeSet) =
              (bccEdgePairOfQuad hd ((0, 0) :: l)[i]).2 := by
            ext1; simp [bccEdgePairOfQuad, hb]
          rw [h_eq]
          exact ha_open.2
      refine isOpenBCCPath_iff.mpr
        ⟨isBCCPath_iff.mpr ⟨by simp [π], hnd.map (quadToBCCVertex_inj hd), ?_, ?_⟩, ?_⟩
      · simp only [π, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        intro u _
        exact quadToBCCVertex_mem_halfSlab hd u
      · rw [List.isChain_map]
        exact hchain.imp fun a b hab ↦ quadToBCCVertex_adj hd hab
      · rw [List.isChain_map]
        exact hopen_chain
  have hθ_pos : 0 < bccTheta d β (bccHalfSlab d 2 1) p := by
    rw [bccTheta_def]
    refine hr_pos.trans_le ?_
    rw [orientedTheta_def, ← h_law,
      map_measureReal_apply (measurable_bccSiteToBondQuad hd) measurableSet_orientedInfEvent]
    exact measureReal_mono hsub (measure_ne_top _ _)
  exact (bccCritProb_le_of_bccTheta_pos hθ_pos).trans_lt hp_lt1

/-- **Sub-unit critical threshold in the half-space**: for every $d \ge 2$ and every backbend
sequence $\beta$, $p^\beta_c(\mathbb{H}) < 1$. -/
theorem bccCritProb_halfSpace_lt_one {d : ℕ} (hd : 2 ≤ d) (β : BackbendSeq) :
    bccCritProb d β (bccHalfSpace d) < 1 :=
  (bccCritProb_anti_set d β (bccHalfSlab_subset_bccHalfSpace d 2 1)).trans_lt
    (bccCritProb_halfSlab_two_one_lt_one hd β)

end HalfSpaceSupercritical

end Papers.arxiv_2108_10025
