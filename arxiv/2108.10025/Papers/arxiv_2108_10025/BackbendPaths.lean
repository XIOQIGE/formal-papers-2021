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

public import Mathlib.Topology.Instances.ENat
public import Papers.arxiv_2108_10025.Defs

import PaperLib.Probability.Percolation.BernoulliProduct

/-!
# Self-Avoiding BCC Paths, $\beta$-Backbend Paths, and Path Surgery

This module defines self-avoiding BCC paths, record levels $h^i(\pi)$, bond configurations,
automorphism pullbacks and shifts, open paths, finite-edge probabilities, $\beta$-backbend
sequences and paths, $k$-cyclic and asymptotically $k$-cyclic sequences, and path surgery lemmas
(spatial and vertical $k$-cyclic symmetries, height bounds, vertical zigzag paths, finite oriented
box reachability, loop-erased concatenation with oriented paths, and strict-top concatenation).

## Main declarations

- `IsBCCPath`, `bccRecordLevel`: self-avoiding BCC paths and running record heights.
- `BCCBondConfig`, `bccBondIsoMap`, `bccBondShift`, `IsOpenBCCPath`, `bccInducedEdges`,
  `bondMeasure_real_forall_open`, `bondMeasure_real_forall_closed`,
  `bondMeasure_real_isOpenBCCPath`: bond configurations, automorphism pullbacks, and finite-edge
  probabilities.
- `BackbendSeq`, `orientedBackbend`, `constBackbend`, `unorientedBackbend`,
  `IsBackbendPathFromTo`, `IsOpenBackbendPathFromTo`, `IsStrictTopOpenBackbendPath`:
  $\beta$-backbend paths and strict-top open backbend paths.
- `IsKCyclic`, `kCyclicMax`, `ConvergesToKCyclic`, `ConvergesFromBelowToKCyclic`,
  `IsKCyclicInLimit`, `IsKCyclicInLimitFromBelow`, `HasStepBound`: cyclic backbend sequences.
- `isBackbendPathFromTo_map_add_of_isKCyclic`,
  `IsBackbendPathFromTo.bccLastCoord_le_end_add_kCyclicMax`, `bccVertZigzagPath`,
  `exists_orientedPath_in_bccRectBox`, `exists_openBackbendPath_concat_oriented`,
  `IsStrictTopOpenBackbendPath.append_tail`: path-surgery and box-reachability tools.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- `\label{section model}` and `\label{def beta backbend path}`: `IsBCCPath`, `bccRecordLevel`,
  `BCCBondConfig`, `IsOpenBCCPath`, `BackbendSeq`, `IsBackbendPathFromTo`,
  `IsOpenBackbendPathFromTo`, `IsKCyclic`, `ConvergesToKCyclic`, `ConvergesFromBelowToKCyclic`,
  `IsKCyclicInLimit`, `IsKCyclicInLimitFromBelow`, `HasStepBound`.
- `\label{appendix proof of prop percolation at smaller probability}`:
  `isBackbendPathFromTo_map_add_of_isKCyclic`,
  `IsBackbendPathFromTo.bccLastCoord_le_end_add_kCyclicMax`, `bccVertZigzagPath`,
  `exists_orientedPath_in_bccRectBox`, `exists_openBackbendPath_concat_oriented`,
  `IsStrictTopOpenBackbendPath.append_tail`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 1. Self-Avoiding BCC Paths and Record Levels -/

section PathsAndRecordLevels

/-- A finite self-avoiding path in $\widehat{\mathbb{V}} \subseteq \mathbb{V}$ is a nonempty list
of distinct vertices in $\widehat{\mathbb{V}}$ whose consecutive entries are adjacent in
`bccGraph d`. -/
def IsBCCPath {d : ℕ} (Vhat : Set (BCCVertex d)) (π : List (BCCVertex d)) : Prop :=
  π ≠ [] ∧ π.Nodup ∧ (∀ x ∈ π, x ∈ Vhat) ∧ π.IsChain (bccGraph d).Adj
theorem isBCCPath_def {d : ℕ} (Vhat : Set (BCCVertex d)) (π : List (BCCVertex d)) :
    IsBCCPath Vhat π =
      (π ≠ [] ∧ π.Nodup ∧ (∀ x ∈ π, x ∈ Vhat) ∧ π.IsChain (bccGraph d).Adj) := (rfl)
@[simp, grind =] theorem isBCCPath_iff {d : ℕ} {Vhat : Set (BCCVertex d)}
    {π : List (BCCVertex d)} :
    IsBCCPath Vhat π ↔
      π ≠ [] ∧ π.Nodup ∧ (∀ x ∈ π, x ∈ Vhat) ∧ π.IsChain (bccGraph d).Adj := (Iff.rfl)
theorem isBCCPath_singleton {d : ℕ} {Vhat : Set (BCCVertex d)} {x : BCCVertex d} :
    IsBCCPath Vhat [x] ↔ x ∈ Vhat := by simp
theorem IsBCCPath.mono {d : ℕ} {Vhat₁ Vhat₂ : Set (BCCVertex d)} {π : List (BCCVertex d)}
    (hsub : Vhat₁ ⊆ Vhat₂) (hπ : IsBCCPath Vhat₁ π) : IsBCCPath Vhat₂ π :=
  ⟨hπ.1, hπ.2.1, fun x hx ↦ hsub (hπ.2.2.1 x hx), hπ.2.2.2⟩
theorem IsBCCPath.of_isPrefix {d : ℕ} {Vhat : Set (BCCVertex d)} {π₁ π₂ : List (BCCVertex d)}
    (hne : π₁ ≠ []) (hpre : π₁ <+: π₂) (hπ : IsBCCPath Vhat π₂) : IsBCCPath Vhat π₁ := by
  obtain ⟨π₃, rfl⟩ := hpre
  exact ⟨hne, (List.nodup_append.mp hπ.2.1).1,
    fun x hx ↦ hπ.2.2.1 x (List.mem_append_left _ hx), (List.isChain_append.mp hπ.2.2.2).1⟩
theorem IsBCCPath.of_isSuffix {d : ℕ} {Vhat : Set (BCCVertex d)} {π₁ π₂ : List (BCCVertex d)}
    (hne : π₁ ≠ []) (hsuf : π₁ <:+ π₂) (hπ : IsBCCPath Vhat π₂) : IsBCCPath Vhat π₁ := by
  obtain ⟨π₀, rfl⟩ := hsuf
  exact ⟨hne, (List.nodup_append.mp hπ.2.1).2.1,
    fun x hx ↦ hπ.2.2.1 x (List.mem_append_right _ hx), (List.isChain_append.mp hπ.2.2.2).2.1⟩

/-- Graph-automorphism invariance of `IsBCCPath`. -/
theorem isBCCPath_map_iso_iff {d : ℕ} {Vhat : Set (BCCVertex d)} {π : List (BCCVertex d)}
    (φ : bccGraph d ≃g bccGraph d) :
    IsBCCPath (φ '' Vhat) (π.map φ) ↔ IsBCCPath Vhat π := by
  simp only [isBCCPath_iff, ne_eq, List.map_eq_nil_iff, List.nodup_map_iff φ.injective,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    φ.injective.mem_set_image, List.isChain_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hadj : (fun a b : BCCVertex d ↦ (bccGraph d).Adj (φ a) (φ b)) = (bccGraph d).Adj := by
    ext a b; exact φ.map_adj_iff
  rw [hadj]

private lemma coe_bccTranslateIso {d : ℕ} (v : BCCVertex d) :
    (bccTranslateIso v : BCCVertex d → BCCVertex d) = (· + v) :=
  funext fun y ↦ bccTranslateIso_apply v y

theorem isBCCPath_map_add_iff {d : ℕ} {Vhat : Set (BCCVertex d)} {π : List (BCCVertex d)}
    (v : BCCVertex d) :
    IsBCCPath (bccTranslateSet Vhat v) (π.map (· + v)) ↔ IsBCCPath Vhat π := by
  rw [bccTranslateSet_def, ← coe_bccTranslateIso v]; exact isBCCPath_map_iso_iff (bccTranslateIso v)

/-- Record level $h^i(\pi) = \max_{j \le i,\, j < |\pi|} \pi^j_d$ attained by $\pi$ up to step $i$
(equal to $0$ when $\pi = []$). -/
def bccRecordLevel {d : ℕ} (π : List (BCCVertex d)) (i : ℕ) : ℤ :=
  if hπ : π = [] then 0
  else
    ((Finset.univ.filter fun j : Fin π.length ↦ j.1 ≤ i).image
      fun j : Fin π.length ↦ bccLastCoord d (π.get j)).max'
      (Finset.Nonempty.image ⟨⟨0, List.length_pos_iff.mpr hπ⟩, by simp⟩ _)
theorem bccRecordLevel_def {d : ℕ} (π : List (BCCVertex d)) (i : ℕ) :
    bccRecordLevel π i =
      if hπ : π = [] then 0
      else
        ((Finset.univ.filter fun j : Fin π.length ↦ j.1 ≤ i).image
          fun j : Fin π.length ↦ bccLastCoord d (π.get j)).max'
          (Finset.Nonempty.image ⟨⟨0, List.length_pos_iff.mpr hπ⟩, by simp⟩ _) := (rfl)
@[simp] theorem bccRecordLevel_nil {d : ℕ} (i : ℕ) :
    bccRecordLevel ([] : List (BCCVertex d)) i = 0 := (rfl)

theorem bccRecordLevel_le_iff {d : ℕ} {π : List (BCCVertex d)} (hπ : π ≠ []) {i : ℕ} {M : ℤ} :
    bccRecordLevel π i ≤ M ↔
      ∀ (j : ℕ) (hj : j < π.length), j ≤ i → bccLastCoord d π[j] ≤ M := by
  rw [bccRecordLevel_def, dite_eq_right hπ, Finset.max'_le_iff]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, forall_exists_index,
    and_imp]
  refine ⟨fun h j hj hji ↦ h _ ⟨j, hj⟩ hji rfl, fun h _ ⟨j, hj⟩ hji heq ↦ ?_⟩
  subst heq; exact h j hj hji

theorem le_bccRecordLevel_iff {d : ℕ} {π : List (BCCVertex d)} (hπ : π ≠ []) {i : ℕ} {M : ℤ} :
    M ≤ bccRecordLevel π i ↔
      ∃ (j : ℕ) (hj : j < π.length), j ≤ i ∧ M ≤ bccLastCoord d π[j] := by
  rw [bccRecordLevel_def, dite_eq_right hπ]
  set S : Finset ℤ := (Finset.univ.filter fun j : Fin π.length ↦ j.1 ≤ i).image
    fun j : Fin π.length ↦ bccLastCoord d (π.get j)
  have hS : S.Nonempty := Finset.Nonempty.image ⟨⟨0, List.length_pos_iff.mpr hπ⟩, by simp⟩ _
  refine ⟨fun h ↦ ?_, fun ⟨j, hj, hji, hM⟩ ↦ hM.trans (Finset.le_max' S _
    (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, rfl⟩))⟩
  obtain ⟨⟨j, hj⟩, hfilt, heq⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
  refine ⟨j, hj, (Finset.mem_filter.mp hfilt).2, ?_⟩
  change M ≤ bccLastCoord d (π.get ⟨j, hj⟩); rw [heq]; exact h

theorem exists_eq_bccRecordLevel {d : ℕ} {π : List (BCCVertex d)} (hπ : π ≠ []) (i : ℕ) :
    ∃ (j : ℕ) (hj : j < π.length), j ≤ i ∧ bccRecordLevel π i = bccLastCoord d π[j] := by
  rw [bccRecordLevel_def, dite_eq_right hπ]
  obtain ⟨⟨j, hj⟩, hfilt, heq⟩ := Finset.mem_image.mp (Finset.max'_mem
    ((Finset.univ.filter fun j : Fin π.length ↦ j.1 ≤ i).image
      fun j : Fin π.length ↦ bccLastCoord d (π.get j))
    (Finset.Nonempty.image ⟨⟨0, List.length_pos_iff.mpr hπ⟩, by simp⟩ _))
  exact ⟨j, hj, (Finset.mem_filter.mp hfilt).2, by simpa using heq.symm⟩

theorem bccLastCoord_le_bccRecordLevel {d : ℕ} {π : List (BCCVertex d)} {i : ℕ}
    (hi : i < π.length) : bccLastCoord d π[i] ≤ bccRecordLevel π i :=
  (le_bccRecordLevel_iff (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi))).mpr
    ⟨i, hi, le_rfl, le_rfl⟩

@[simp] theorem bccRecordLevel_zero {d : ℕ} {π : List (BCCVertex d)} (hπ : π ≠ []) :
    bccRecordLevel π 0 = bccLastCoord d (π[0]'(List.length_pos_iff.mpr hπ)) := by
  refine le_antisymm ((bccRecordLevel_le_iff hπ).mpr fun j _ hj0 ↦ ?_)
    (bccLastCoord_le_bccRecordLevel (List.length_pos_iff.mpr hπ))
  obtain rfl : j = 0 := Nat.le_zero.mp hj0; exact le_rfl

theorem bccRecordLevel_mono {d : ℕ} (π : List (BCCVertex d)) : Monotone (bccRecordLevel π) := by
  intro i₁ i₂ hi
  by_cases hπ : π = []
  · subst hπ; simp
  · exact (bccRecordLevel_le_iff hπ).mpr fun j hj hj1 ↦
      (le_bccRecordLevel_iff hπ).mpr ⟨j, hj, hj1.trans hi, le_rfl⟩

theorem bccRecordLevel_nonneg {d : ℕ} {π : List (BCCVertex d)} {x : BCCVertex d}
    (hhead : π.head? = some x) (hx : 0 ≤ bccLastCoord d x) (i : ℕ) :
    0 ≤ bccRecordLevel π i := by
  cases π with
  | nil => simp at hhead
  | cons a xs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    exact hx.trans ((bccRecordLevel_zero (List.cons_ne_nil a xs)).symm.le.trans
      (bccRecordLevel_mono (a :: xs) (Nat.zero_le i)))

theorem bccRecordLevel_append_of_lt {d : ℕ} {π₁ : List (BCCVertex d)} (π₂ : List (BCCVertex d))
    {i : ℕ} (hi : i < π₁.length) : bccRecordLevel (π₁ ++ π₂) i = bccRecordLevel π₁ i := by
  have hπ₁ : π₁ ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi)
  have hπ : π₁ ++ π₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hπ₁ π₂
  refine le_antisymm ((bccRecordLevel_le_iff hπ).mpr fun j _ hji ↦ ?_)
    ((bccRecordLevel_le_iff hπ₁).mpr fun j hj hji ↦ ?_)
  · have hj₁ : j < π₁.length := lt_of_le_of_lt hji hi
    rw [List.getElem_append_left hj₁]
    exact (le_bccRecordLevel_iff hπ₁).mpr ⟨j, hj₁, hji, le_rfl⟩
  · exact (le_bccRecordLevel_iff hπ).mpr
      ⟨j, by rw [List.length_append]; omega, hji, by rw [List.getElem_append_left hj]⟩

theorem bccRecordLevel_of_isPrefix {d : ℕ} {π₁ π₂ : List (BCCVertex d)} (hpre : π₁ <+: π₂)
    {i : ℕ} (hi : i < π₁.length) : bccRecordLevel π₂ i = bccRecordLevel π₁ i := by
  obtain ⟨π₃, rfl⟩ := hpre; exact bccRecordLevel_append_of_lt π₃ hi

theorem bccRecordLevel_map_add {d : ℕ} {π : List (BCCVertex d)} (hπ : π ≠ []) (v : BCCVertex d)
    (i : ℕ) : bccRecordLevel (π.map (· + v)) i = bccRecordLevel π i + bccLastCoord d v := by
  have hmap : π.map (· + v) ≠ [] := by simpa using hπ
  refine le_antisymm ((bccRecordLevel_le_iff hmap).mpr fun j hj hji ↦ ?_) ?_
  · rw [List.length_map] at hj; rw [List.getElem_map, map_add]
    exact add_le_add ((le_bccRecordLevel_iff hπ).mpr ⟨j, hj, hji, le_rfl⟩) le_rfl
  · obtain ⟨j, hj, hji, heq⟩ := exists_eq_bccRecordLevel hπ i
    rw [heq, ← map_add]
    exact (le_bccRecordLevel_iff hmap).mpr ⟨j, by simpa using hj, hji, by rw [List.getElem_map]⟩

/-- Invariance of `bccRecordLevel` under maps preserving `bccLastCoord d`. -/
theorem bccRecordLevel_map_of_lastCoord_eq {d : ℕ} {f : BCCVertex d → BCCVertex d}
    (hf : ∀ z, bccLastCoord d (f z) = bccLastCoord d z) (π : List (BCCVertex d)) (i : ℕ) :
    bccRecordLevel (π.map f) i = bccRecordLevel π i := by
  by_cases hπ : π = []
  · subst hπ; simp
  · have hmap : π.map f ≠ [] := by simpa using hπ
    refine le_antisymm ((bccRecordLevel_le_iff hmap).mpr fun j hj hji ↦ ?_)
      ((bccRecordLevel_le_iff hπ).mpr fun j hj hji ↦ ?_)
    · rw [List.length_map] at hj; rw [List.getElem_map, hf]
      exact (le_bccRecordLevel_iff hπ).mpr ⟨j, hj, hji, le_rfl⟩
    · exact (le_bccRecordLevel_iff hmap).mpr
        ⟨j, by simpa using hj, hji, by rw [List.getElem_map, hf]⟩

theorem bccRecordLevel_succ {d : ℕ} {π : List (BCCVertex d)} {i : ℕ} (hi : i + 1 < π.length) :
    bccRecordLevel π (i + 1) = max (bccRecordLevel π i) (bccLastCoord d π[i + 1]) := by
  have hπ : π ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi)
  refine le_antisymm ((bccRecordLevel_le_iff hπ).mpr fun j hj hji ↦ ?_)
    (max_le (bccRecordLevel_mono π (Nat.le_succ i)) (bccLastCoord_le_bccRecordLevel hi))
  rcases Nat.of_le_succ hji with hle | rfl
  · exact ((le_bccRecordLevel_iff hπ).mpr ⟨j, hj, hle, le_rfl⟩).trans (le_max_left _ _)
  · exact le_max_right _ _

end PathsAndRecordLevels

/-! ### 2. Bond Configurations, Symmetries, Open Paths, and Finite-Edge Probabilities -/

section BondConfigsAndOpenPaths

/-- Bond configuration space $\Omega = \mathbb{E} \to \mathrm{Bool}$ on `bccGraph d`. -/
abbrev BCCBondConfig (d : ℕ) : Type := (bccGraph d).edgeSet → Bool

/-- Pullback of a bond configuration $\omega : \Omega$ along a graph automorphism $\varphi$. -/
def bccBondIsoMap {d : ℕ} (φ : bccGraph d ≃g bccGraph d) (ω : BCCBondConfig d) :
    BCCBondConfig d := fun e ↦ ω (φ.toHom.mapEdgeSet e)
theorem bccBondIsoMap_def {d : ℕ} (φ : bccGraph d ≃g bccGraph d) (ω : BCCBondConfig d) :
    bccBondIsoMap φ ω = fun e ↦ ω (φ.toHom.mapEdgeSet e) := (rfl)
@[simp, grind =] theorem bccBondIsoMap_apply {d : ℕ} (φ : bccGraph d ≃g bccGraph d)
    (ω : BCCBondConfig d) (e : (bccGraph d).edgeSet) :
    bccBondIsoMap φ ω e = ω (φ.toHom.mapEdgeSet e) := (rfl)
theorem measurable_bccBondIsoMap {d : ℕ} (φ : bccGraph d ≃g bccGraph d) :
    Measurable (bccBondIsoMap φ) :=
  Measurable.of_eval fun e ↦ measurable_pi_apply (φ.toHom.mapEdgeSet e)
@[simp] theorem map_bccBondIsoMap_bondMeasure {d : ℕ} (φ : bccGraph d ≃g bccGraph d)
    (p : unitInterval) :
    ((bccGraph d).bondMeasure p).map (bccBondIsoMap φ) = (bccGraph d).bondMeasure p := by
  rw [bondMeasure_def]
  exact SimpleGraph.map_precomp_bernoulliHomMeasure (Hom.mapEdgeSet.injective _ φ.injective) p
theorem measurePreserving_bccBondIsoMap {d : ℕ} (φ : bccGraph d ≃g bccGraph d) (p : unitInterval) :
    MeasurePreserving (bccBondIsoMap φ)
      ((bccGraph d).bondMeasure p) ((bccGraph d).bondMeasure p) :=
  ⟨measurable_bccBondIsoMap φ, map_bccBondIsoMap_bondMeasure φ p⟩
theorem bondOpenGraph_bccBondIsoMap_adj {d : ℕ} (φ : bccGraph d ≃g bccGraph d)
    (ω : BCCBondConfig d) (x y : BCCVertex d) :
    ((bccGraph d).bondOpenGraph (bccBondIsoMap φ ω)).Adj x y ↔
      ((bccGraph d).bondOpenGraph ω).Adj (φ x) (φ y) := by
  simp only [bondOpenGraph_adj, bccBondIsoMap_apply]
  refine ⟨fun ⟨hadj, hω⟩ ↦ ⟨φ.map_adj_iff.mpr hadj, ?_⟩,
    fun ⟨hadj, hω⟩ ↦ ⟨φ.map_adj_iff.mp hadj, ?_⟩⟩ <;> exact hω

/-- Lattice bond-shift operator pulling back $\omega : \Omega$ along $y \mapsto y + v$. -/
def bccBondShift {d : ℕ} (v : BCCVertex d) (ω : BCCBondConfig d) : BCCBondConfig d :=
  bccBondIsoMap (bccTranslateIso v) ω
theorem bccBondShift_def {d : ℕ} (v : BCCVertex d) (ω : BCCBondConfig d) :
    bccBondShift v ω = fun e ↦ ω ((bccTranslateIso v).toHom.mapEdgeSet e) := (rfl)
@[simp, grind =] theorem bccBondShift_apply {d : ℕ} (v : BCCVertex d) (ω : BCCBondConfig d)
    (e : (bccGraph d).edgeSet) :
    bccBondShift v ω e = ω ((bccTranslateIso v).toHom.mapEdgeSet e) := (rfl)
@[simp] theorem bccBondShift_zero {d : ℕ} (ω : BCCBondConfig d) :
    bccBondShift (0 : BCCVertex d) ω = ω := by
  funext ⟨e, he⟩; refine congrArg ω (Subtype.ext ?_)
  induction e using Sym2.ind with | _ x y => simp [Hom.mapEdgeSet]
theorem bccBondShift_add {d : ℕ} (u v : BCCVertex d) (ω : BCCBondConfig d) :
    bccBondShift u (bccBondShift v ω) = bccBondShift (u + v) ω := by
  funext ⟨e, he⟩; refine congrArg ω (Subtype.ext ?_)
  induction e using Sym2.ind with | _ x y => simp [Hom.mapEdgeSet, add_assoc]
theorem bccBondShift_iterate {d : ℕ} (n : ℕ) (v : BCCVertex d) (ω : BCCBondConfig d) :
    (bccBondShift v)^[n] ω = bccBondShift (n • v) ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, bccBondShift_add, succ_nsmul']
theorem measurable_bccBondShift {d : ℕ} (v : BCCVertex d) : Measurable (bccBondShift v) :=
  measurable_bccBondIsoMap (bccTranslateIso v)
@[simp] theorem map_bccBondShift_bondMeasure {d : ℕ} (v : BCCVertex d) (p : unitInterval) :
    ((bccGraph d).bondMeasure p).map (bccBondShift v) = (bccGraph d).bondMeasure p :=
  map_bccBondIsoMap_bondMeasure (bccTranslateIso v) p
theorem measurePreserving_bccBondShift {d : ℕ} (v : BCCVertex d) (p : unitInterval) :
    MeasurePreserving (bccBondShift v) ((bccGraph d).bondMeasure p) ((bccGraph d).bondMeasure p) :=
  measurePreserving_bccBondIsoMap (bccTranslateIso v) p
theorem bondOpenGraph_bccBondShift_adj {d : ℕ} (v : BCCVertex d) (ω : BCCBondConfig d)
    (x y : BCCVertex d) :
    ((bccGraph d).bondOpenGraph (bccBondShift v ω)).Adj x y ↔
      ((bccGraph d).bondOpenGraph ω).Adj (x + v) (y + v) := by
  simpa [bccTranslateIso_apply] using bondOpenGraph_bccBondIsoMap_adj (bccTranslateIso v) ω x y

/-- Open self-avoiding path in $\widehat{\mathbb{V}} \subseteq \mathbb{V}$ under $\omega$. -/
def IsOpenBCCPath {d : ℕ} (ω : BCCBondConfig d) (Vhat : Set (BCCVertex d))
    (π : List (BCCVertex d)) : Prop :=
  IsBCCPath Vhat π ∧ π.IsChain ((bccGraph d).bondOpenGraph ω).Adj
theorem isOpenBCCPath_def {d : ℕ} (ω : BCCBondConfig d) (Vhat : Set (BCCVertex d))
    (π : List (BCCVertex d)) :
    IsOpenBCCPath ω Vhat π =
      (IsBCCPath Vhat π ∧ π.IsChain ((bccGraph d).bondOpenGraph ω).Adj) := (rfl)
@[simp, grind =] theorem isOpenBCCPath_iff {d : ℕ} {ω : BCCBondConfig d}
    {Vhat : Set (BCCVertex d)} {π : List (BCCVertex d)} :
    IsOpenBCCPath ω Vhat π ↔
      IsBCCPath Vhat π ∧ π.IsChain ((bccGraph d).bondOpenGraph ω).Adj := (Iff.rfl)
theorem isOpenBCCPath_singleton {d : ℕ} {ω : BCCBondConfig d} {Vhat : Set (BCCVertex d)}
    {x : BCCVertex d} : IsOpenBCCPath ω Vhat [x] ↔ x ∈ Vhat := by simp
theorem IsOpenBCCPath.mono_config {d : ℕ} {ω₁ ω₂ : BCCBondConfig d} (hle : ω₁ ≤ ω₂)
    {Vhat : Set (BCCVertex d)} {π : List (BCCVertex d)} (h : IsOpenBCCPath ω₁ Vhat π) :
    IsOpenBCCPath ω₂ Vhat π :=
  ⟨h.1, h.2.imp fun _ _ hadj ↦ (bccGraph d).bondOpenGraph_mono hle hadj⟩
theorem IsOpenBCCPath.mono_set {d : ℕ} {ω : BCCBondConfig d} {Vhat₁ Vhat₂ : Set (BCCVertex d)}
    (hsub : Vhat₁ ⊆ Vhat₂) {π : List (BCCVertex d)} (h : IsOpenBCCPath ω Vhat₁ π) :
    IsOpenBCCPath ω Vhat₂ π := ⟨h.1.mono hsub, h.2⟩
theorem IsOpenBCCPath.of_isPrefix {d : ℕ} {ω : BCCBondConfig d} {Vhat : Set (BCCVertex d)}
    {π₁ π₂ : List (BCCVertex d)} (hne : π₁ ≠ []) (hpre : π₁ <+: π₂)
    (h : IsOpenBCCPath ω Vhat π₂) : IsOpenBCCPath ω Vhat π₁ := by
  obtain ⟨π₃, rfl⟩ := hpre; exact ⟨h.1.of_isPrefix hne ⟨π₃, rfl⟩, (List.isChain_append.mp h.2).1⟩
theorem IsOpenBCCPath.of_isSuffix {d : ℕ} {ω : BCCBondConfig d} {Vhat : Set (BCCVertex d)}
    {π₁ π₂ : List (BCCVertex d)} (hne : π₁ ≠ []) (hsuf : π₁ <:+ π₂)
    (h : IsOpenBCCPath ω Vhat π₂) : IsOpenBCCPath ω Vhat π₁ := by
  obtain ⟨π₀, rfl⟩ := hsuf; exact ⟨h.1.of_isSuffix hne ⟨π₀, rfl⟩, (List.isChain_append.mp h.2).2.1⟩
theorem isOpenBCCPath_bccBondIsoMap_iff {d : ℕ} {ω : BCCBondConfig d} {Vhat : Set (BCCVertex d)}
    {π : List (BCCVertex d)} (φ : bccGraph d ≃g bccGraph d) :
    IsOpenBCCPath (bccBondIsoMap φ ω) Vhat π ↔ IsOpenBCCPath ω (φ '' Vhat) (π.map φ) := by
  rw [isOpenBCCPath_iff, isOpenBCCPath_iff, isBCCPath_map_iso_iff φ, List.isChain_map]
  have hadj : (fun a b : BCCVertex d ↦ ((bccGraph d).bondOpenGraph ω).Adj (φ a) (φ b)) =
      ((bccGraph d).bondOpenGraph (bccBondIsoMap φ ω)).Adj := by
    ext a b; exact (bondOpenGraph_bccBondIsoMap_adj φ ω a b).symm
  rw [hadj]
theorem isOpenBCCPath_bccBondShift_iff {d : ℕ} {ω : BCCBondConfig d} {Vhat : Set (BCCVertex d)}
    {π : List (BCCVertex d)} (v : BCCVertex d) :
    IsOpenBCCPath (bccBondShift v ω) Vhat π ↔
      IsOpenBCCPath ω (bccTranslateSet Vhat v) (π.map (· + v)) := by
  rw [bccTranslateSet_def, ← coe_bccTranslateIso v]
  exact isOpenBCCPath_bccBondIsoMap_iff (bccTranslateIso v)

/-- Probability that every edge in a finite edge set $E$ has state $b \in \mathrm{Bool}$. -/
theorem bondMeasure_real_forall_eq {d : ℕ} (E : Finset (bccGraph d).edgeSet) (b : Bool)
    (p : unitInterval) :
    ((bccGraph d).bondMeasure p).real {ω | ∀ e ∈ E, ω e = b} =
      (if b then (p : ℝ) else 1 - (p : ℝ)) ^ E.card := by
  let S : Set (bccGraph d).edgeSet := (E : Set (bccGraph d).edgeSet)
  let c : S → Bool := fun _ ↦ b
  have hpre : {ω : BCCBondConfig d | ∀ e ∈ E, ω e = b} =
      S.domRestrict ⁻¹' ({c} : Set (S → Bool)) := by
    ext ω; simp [S, c, funext_iff]
  have hmeas_dom : Measurable (S.domRestrict : BCCBondConfig d → (S → Bool)) :=
    Measurable.of_eval fun e : S ↦ measurable_pi_apply e.1
  rw [hpre, ← map_measureReal_apply hmeas_dom
      (Set.to_countable ({c} : Set (S → Bool))).measurableSet,
    bondMeasure_def, bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
    bernoulliProdMeasure_real_singleton]
  cases b <;> simp [c, S]
theorem bondMeasure_real_forall_open {d : ℕ} (E : Finset (bccGraph d).edgeSet) (p : unitInterval) :
    ((bccGraph d).bondMeasure p).real {ω | ∀ e ∈ E, ω e = true} = (p : ℝ) ^ E.card := by
  simpa using bondMeasure_real_forall_eq E true p
theorem bondMeasure_real_forall_closed {d : ℕ} (E : Finset (bccGraph d).edgeSet)
    (p : unitInterval) :
    ((bccGraph d).bondMeasure p).real {ω | ∀ e ∈ E, ω e = false} = (1 - (p : ℝ)) ^ E.card := by
  simpa using bondMeasure_real_forall_eq E false p

/-- Probability that a fixed self-avoiding BCC path $\pi$ is open equals $p^{|\pi| - 1}$. -/
theorem bondMeasure_real_isOpenBCCPath {d : ℕ} {Vhat : Set (BCCVertex d)} {π : List (BCCVertex d)}
    (hπ : IsBCCPath Vhat π) (p : unitInterval) :
    ((bccGraph d).bondMeasure p).real {ω | IsOpenBCCPath ω Vhat π} = (p : ℝ) ^ (π.length - 1) := by
  let f : Fin (π.length - 1) → (bccGraph d).edgeSet := fun i ↦
    ⟨s(π[i.1]'(by omega), π[i.1 + 1]'(by omega)),
      (bccGraph d).mem_edgeSet.mpr (List.IsChain.getElem hπ.2.2.2 i.1 (by omega))⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hnd := List.nodup_iff_injective_getElem.mp hπ.2.1
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (@hnd ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ h1)
      exact Fin.ext this
    · have ha := congrArg Fin.val (@hnd ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ h1)
      have hb := congrArg Fin.val (@hnd ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ h2)
      dsimp at ha hb; omega
  let E : Finset (bccGraph d).edgeSet := Finset.univ.image f
  have hcard : E.card = π.length - 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hset : {ω : BCCBondConfig d | IsOpenBCCPath ω Vhat π} = {ω | ∀ e ∈ E, ω e = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, isOpenBCCPath_iff, hπ, true_and, List.isChain_iff_getElem, E,
      Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    refine ⟨fun h i ↦ ((bondOpenGraph_adj _ _ _ _).mp (h i.1 (by omega))).2, fun h i hi ↦ ?_⟩
    exact (bondOpenGraph_adj _ _ _ _).mpr ⟨List.IsChain.getElem hπ.2.2.2 i hi, h ⟨i, by omega⟩⟩
  rw [hset, bondMeasure_real_forall_open, hcard]

/-- Finite set of all edges of `bccGraph d` having both endpoints in a finite vertex set $F$. -/
def bccInducedEdges {d : ℕ} (F : Finset (BCCVertex d)) : Finset (bccGraph d).edgeSet :=
  F.biUnion fun x ↦ ((bccNeighbors x).filter (· ∈ F)).attach.image fun y ↦
    ⟨s(x, y.1), (bccGraph d).mem_edgeSet.mpr (mem_bccNeighbors_iff.mp (Finset.mem_filter.mp y.2).1)⟩
theorem mem_bccInducedEdges_iff {d : ℕ} {F : Finset (BCCVertex d)} {x y : BCCVertex d}
    (hadj : (bccGraph d).Adj x y) :
    (⟨s(x, y), (bccGraph d).mem_edgeSet.mpr hadj⟩ : (bccGraph d).edgeSet) ∈ bccInducedEdges F ↔
      x ∈ F ∧ y ∈ F := by
  rw [bccInducedEdges, Finset.mem_biUnion]
  refine ⟨fun ⟨u, hu, hmem⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨x, hx, Finset.mem_image.mpr
    ⟨⟨y, Finset.mem_filter.mpr ⟨mem_bccNeighbors_iff.mpr hadj, hy⟩⟩, Finset.mem_attach _ _, rfl⟩⟩⟩
  obtain ⟨⟨v, hv⟩, _, heq⟩ := Finset.mem_image.mp hmem
  have hvF : v ∈ F := (Finset.mem_filter.mp hv).2
  rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu, hvF⟩
  · exact ⟨hvF, hu⟩
theorem isOpenBCCPath_of_forall_bccInducedEdges {d : ℕ} {F : Finset (BCCVertex d)}
    {ω : BCCBondConfig d} (hopen : ∀ e ∈ bccInducedEdges F, ω e = true)
    {π : List (BCCVertex d)} (hπ : IsBCCPath (F : Set (BCCVertex d)) π) :
    IsOpenBCCPath ω (F : Set (BCCVertex d)) π := by
  refine ⟨hπ, List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
  have hadj : (bccGraph d).Adj π[i] π[i + 1] := List.IsChain.getElem hπ.2.2.2 i hi
  exact (bondOpenGraph_adj _ _ _ _).mpr ⟨hadj, hopen _ ((mem_bccInducedEdges_iff hadj).mpr
    ⟨hπ.2.2.1 _ (List.getElem_mem _), hπ.2.2.1 _ (List.getElem_mem _)⟩)⟩

end BondConfigsAndOpenPaths

/-! ### 3. $\beta$-Backbend Sequences, Paths, and Cyclic Properties -/

section BackbendPathsAndSeqs

/-- Backbend sequence $\beta : \mathbb{Z}_+ \to \mathbb{Z}_+ \cup \{\infty\}$. -/
abbrev BackbendSeq : Type := ℕ → ℕ∞
/-- Oriented backbend sequence $\beta \equiv 0$, forbidding any downward retreat. -/
def orientedBackbend : BackbendSeq := 0
@[simp, grind =] theorem orientedBackbend_apply (n : ℕ) : orientedBackbend n = 0 := (rfl)
/-- Constant finite backbend sequence $\beta \equiv b$ for $b \in \mathbb{N}$. -/
def constBackbend (b : ℕ) : BackbendSeq := fun _ ↦ (b : ℕ∞)
@[simp, grind =] theorem constBackbend_apply (b n : ℕ) : constBackbend b n = (b : ℕ∞) := (rfl)
@[simp] theorem constBackbend_zero : constBackbend 0 = orientedBackbend := (rfl)
/-- Ordinary (unoriented) backbend sequence $\beta \equiv \infty$, allowing arbitrary retreats. -/
def unorientedBackbend : BackbendSeq := fun _ ↦ ⊤
@[simp, grind =] theorem unorientedBackbend_apply (n : ℕ) : unorientedBackbend n = ⊤ := (rfl)
theorem orientedBackbend_le (β : BackbendSeq) : orientedBackbend ≤ β := fun _ ↦ bot_le
theorem le_unorientedBackbend (β : BackbendSeq) : β ≤ unorientedBackbend := fun _ ↦ le_top

/-- A self-avoiding path $\pi = (x^0 = x, \dots, x^n = y)$ in $\widehat{\mathbb{V}}$ from $x$ (with
$x_d \ge 0$) to $y$ is a $\beta$-backbend path if at every step $i$, whenever
$\beta(h^i(\pi)) = b < \infty$, the integer retreat satisfies $h^i(\pi) - b \le \pi^i_d$. -/
def IsBackbendPathFromTo {d : ℕ} (β : BackbendSeq) (Vhat : Set (BCCVertex d))
    (x y : BCCVertex d) (π : List (BCCVertex d)) : Prop :=
  0 ≤ bccLastCoord d x ∧ IsBCCPath Vhat π ∧ π.head? = some x ∧ π.getLast? = some y ∧
    ∀ (i : ℕ) (hi : i < π.length) (b : ℕ),
      β (bccRecordLevel π i).toNat = (b : ℕ∞) → bccRecordLevel π i - (b : ℤ) ≤ bccLastCoord d π[i]
theorem isBackbendPathFromTo_def {d : ℕ} (β : BackbendSeq) (Vhat : Set (BCCVertex d))
    (x y : BCCVertex d) (π : List (BCCVertex d)) :
    IsBackbendPathFromTo β Vhat x y π =
      (0 ≤ bccLastCoord d x ∧ IsBCCPath Vhat π ∧ π.head? = some x ∧ π.getLast? = some y ∧
        ∀ (i : ℕ) (hi : i < π.length) (b : ℕ),
          β (bccRecordLevel π i).toNat = (b : ℕ∞) →
            bccRecordLevel π i - (b : ℤ) ≤ bccLastCoord d π[i]) := (rfl)
private lemma forall_nat_retreat_iff_toNat_le {h z : ℤ} (hz : z ≤ h) (m : ℕ∞) :
    (∀ b : ℕ, m = (b : ℕ∞) → h - (b : ℤ) ≤ z) ↔ ((h - z).toNat : ℕ∞) ≤ m := by
  cases m with
  | top => simp
  | coe b => simp only [Nat.cast_inj, forall_eq', Nat.cast_le]; omega
@[simp, grind =] theorem isBackbendPathFromTo_iff {d : ℕ} {β : BackbendSeq}
    {Vhat : Set (BCCVertex d)} {x y : BCCVertex d} {π : List (BCCVertex d)} :
    IsBackbendPathFromTo β Vhat x y π ↔
      0 ≤ bccLastCoord d x ∧ IsBCCPath Vhat π ∧ π.head? = some x ∧ π.getLast? = some y ∧
        ∀ (i : ℕ) (hi : i < π.length),
          ((bccRecordLevel π i - bccLastCoord d π[i]).toNat : ℕ∞) ≤
            β (bccRecordLevel π i).toNat := by
  rw [isBackbendPathFromTo_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦
      forall_nat_retreat_iff_toNat_le (bccLastCoord_le_bccRecordLevel hi) _

/-- An open $\beta$-backbend path in $\widehat{\mathbb{V}}$ from $x$ to $y$ under $\omega$. -/
def IsOpenBackbendPathFromTo {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat : Set (BCCVertex d)) (x y : BCCVertex d) (π : List (BCCVertex d)) : Prop :=
  IsBackbendPathFromTo β Vhat x y π ∧ IsOpenBCCPath ω Vhat π
theorem isOpenBackbendPathFromTo_def {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat : Set (BCCVertex d)) (x y : BCCVertex d) (π : List (BCCVertex d)) :
    IsOpenBackbendPathFromTo ω β Vhat x y π =
      (IsBackbendPathFromTo β Vhat x y π ∧ IsOpenBCCPath ω Vhat π) := (rfl)
@[simp, grind =] theorem isOpenBackbendPathFromTo_iff {d : ℕ} {ω : BCCBondConfig d}
    {β : BackbendSeq} {Vhat : Set (BCCVertex d)} {x y : BCCVertex d} {π : List (BCCVertex d)} :
    IsOpenBackbendPathFromTo ω β Vhat x y π ↔
      IsBackbendPathFromTo β Vhat x y π ∧ IsOpenBCCPath ω Vhat π := (Iff.rfl)
theorem isBackbendPathFromTo_singleton_self {d : ℕ} {β : BackbendSeq} {Vhat : Set (BCCVertex d)}
    {x : BCCVertex d} :
    IsBackbendPathFromTo β Vhat x x [x] ↔ 0 ≤ bccLastCoord d x ∧ x ∈ Vhat := by
  simp [isBackbendPathFromTo_iff]
theorem isOpenBackbendPathFromTo_singleton_self {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {Vhat : Set (BCCVertex d)} {x : BCCVertex d} :
    IsOpenBackbendPathFromTo ω β Vhat x x [x] ↔ 0 ≤ bccLastCoord d x ∧ x ∈ Vhat := by
  simp [isOpenBackbendPathFromTo_iff]
theorem IsBackbendPathFromTo.mono_seq {d : ℕ} {β₁ β₂ : BackbendSeq} (hβ : β₁ ≤ β₂)
    {Vhat : Set (BCCVertex d)} {x y : BCCVertex d} {π : List (BCCVertex d)}
    (h : IsBackbendPathFromTo β₁ Vhat x y π) : IsBackbendPathFromTo β₂ Vhat x y π := by
  rw [isBackbendPathFromTo_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i hi ↦ (h.2.2.2.2 i hi).trans (hβ _)⟩
theorem IsBackbendPathFromTo.mono_set {d : ℕ} {β : BackbendSeq} {Vhat₁ Vhat₂ : Set (BCCVertex d)}
    (hsub : Vhat₁ ⊆ Vhat₂) {x y : BCCVertex d} {π : List (BCCVertex d)}
    (h : IsBackbendPathFromTo β Vhat₁ x y π) : IsBackbendPathFromTo β Vhat₂ x y π := by
  rw [isBackbendPathFromTo_iff] at h ⊢
  exact ⟨h.1, h.2.1.mono hsub, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
theorem IsOpenBackbendPathFromTo.mono {d : ℕ} {ω₁ ω₂ : BCCBondConfig d} (hω : ω₁ ≤ ω₂)
    {β₁ β₂ : BackbendSeq} (hβ : β₁ ≤ β₂) {Vhat₁ Vhat₂ : Set (BCCVertex d)} (hV : Vhat₁ ⊆ Vhat₂)
    {x y : BCCVertex d} {π : List (BCCVertex d)}
    (h : IsOpenBackbendPathFromTo ω₁ β₁ Vhat₁ x y π) :
    IsOpenBackbendPathFromTo ω₂ β₂ Vhat₂ x y π :=
  ⟨(h.1.mono_seq hβ).mono_set hV, (h.2.mono_config hω).mono_set hV⟩
theorem IsBackbendPathFromTo.end_mem {d : ℕ} {β : BackbendSeq} {Vhat : Set (BCCVertex d)}
    {x y : BCCVertex d} {π : List (BCCVertex d)} (h : IsBackbendPathFromTo β Vhat x y π) :
    y ∈ Vhat := h.2.1.2.2.1 y (List.mem_of_getLast? h.2.2.2.1)
theorem IsBackbendPathFromTo.start_mem {d : ℕ} {β : BackbendSeq} {Vhat : Set (BCCVertex d)}
    {x y : BCCVertex d} {π : List (BCCVertex d)} (h : IsBackbendPathFromTo β Vhat x y π) :
    x ∈ Vhat := h.2.1.2.2.1 x (List.mem_of_head? h.2.2.1)
theorem IsBackbendPathFromTo.of_isPrefix {d : ℕ} {β : BackbendSeq} {Vhat : Set (BCCVertex d)}
    {x y z : BCCVertex d} {π₁ π₂ : List (BCCVertex d)} (hne : π₁ ≠ []) (hpre : π₁ <+: π₂)
    (hlast : π₁.getLast? = some z) (h : IsBackbendPathFromTo β Vhat x y π₂) :
    IsBackbendPathFromTo β Vhat x z π₁ := by
  rw [isBackbendPathFromTo_iff] at h ⊢
  obtain ⟨π₃, rfl⟩ := hpre
  refine ⟨h.1, h.2.1.of_isPrefix hne ⟨π₃, rfl⟩, ?_, hlast, fun i hi ↦ ?_⟩
  · cases π₁ with | nil => contradiction | cons a xs => simpa using h.2.2.1
  · have hi₂ : i < (π₁ ++ π₃).length := by rw [List.length_append]; omega
    simpa only [bccRecordLevel_append_of_lt π₃ hi, List.getElem_append_left hi] using
      h.2.2.2.2 i hi₂
theorem IsOpenBackbendPathFromTo.of_isPrefix {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {Vhat : Set (BCCVertex d)} {x y z : BCCVertex d} {π₁ π₂ : List (BCCVertex d)} (hne : π₁ ≠ [])
    (hpre : π₁ <+: π₂) (hlast : π₁.getLast? = some z)
    (h : IsOpenBackbendPathFromTo ω β Vhat x y π₂) :
    IsOpenBackbendPathFromTo ω β Vhat x z π₁ :=
  ⟨h.1.of_isPrefix hne hpre hlast, h.2.of_isPrefix hne hpre⟩

theorem IsBackbendPathFromTo.bccLastCoord_eq_of_oriented {d : ℕ} (hd : 0 < d)
    {Vhat : Set (BCCVertex d)} {x y : BCCVertex d} {π : List (BCCVertex d)}
    (h : IsBackbendPathFromTo orientedBackbend Vhat x y π) :
    ∀ (i : ℕ) (hi : i < π.length), bccLastCoord d π[i] = bccLastCoord d x + (i : ℤ) := by
  rw [isBackbendPathFromTo_iff] at h
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rcases i with _ | i
    · cases π with
      | nil => simp at hi
      | cons a xs =>
        have ha : a = x := by simpa using h.2.2.1
        subst ha; simp
    · have hi' : i < π.length := Nat.lt_of_succ_lt hi
      have hprev := ih i (Nat.lt_succ_self i) hi'
      have habs := abs_bccLastCoord_sub_eq_one_of_adj hd (List.IsChain.getElem h.2.1.2.2.2 i hi)
      have hret := h.2.2.2.2 (i + 1) hi
      simp only [orientedBackbend_apply, nonpos_iff_eq_zero, Nat.cast_eq_zero,
        Int.toNat_eq_zero] at hret
      have hprev_rec : bccRecordLevel π i = bccLastCoord d π[i] := by
        have hπ : π ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi)
        refine le_antisymm ((bccRecordLevel_le_iff hπ).mpr fun j hj hji ↦ ?_)
          (bccLastCoord_le_bccRecordLevel hi')
        rcases eq_or_lt_of_le hji with rfl | hlt
        · exact le_rfl
        · rw [ih j (Nat.lt_trans hlt (Nat.lt_succ_self i)) hj, hprev]; omega
      have hnext_le := bccLastCoord_le_bccRecordLevel hi
      have hrec_eq := bccRecordLevel_succ hi
      have hmax : bccLastCoord d π[i] ≤ bccLastCoord d π[i + 1] := by
        rw [← hprev_rec, ← le_antisymm (by omega) hnext_le, hrec_eq]; exact le_max_left _ _
      have habs_cases := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp habs
      omega

theorem isBackbendPathFromTo_unorientedBackbend_iff {d : ℕ} {Vhat : Set (BCCVertex d)}
    {x y : BCCVertex d} {π : List (BCCVertex d)} :
    IsBackbendPathFromTo unorientedBackbend Vhat x y π ↔
      0 ≤ bccLastCoord d x ∧ IsBCCPath Vhat π ∧ π.head? = some x ∧ π.getLast? = some y := by
  simp [isBackbendPathFromTo_iff]

/-- A backbend sequence $\beta$ is $k$-cyclic ($k \ge 1$) if $\beta_i < \infty$ and
$\beta_{k n + i} = \beta_i$ for all $0 \le i < k$ and $n \in \mathbb{N}$. -/
def IsKCyclic (k : ℕ) (β : BackbendSeq) : Prop :=
  0 < k ∧ (∀ i < k, β i ≠ ⊤) ∧ ∀ i < k, ∀ n : ℕ, β (k * n + i) = β i
theorem isKCyclic_def (k : ℕ) (β : BackbendSeq) :
    IsKCyclic k β =
      (0 < k ∧ (∀ i < k, β i ≠ ⊤) ∧ ∀ i < k, ∀ n : ℕ, β (k * n + i) = β i) := (rfl)
@[simp, grind =] theorem isKCyclic_iff {k : ℕ} {β : BackbendSeq} :
    IsKCyclic k β ↔
      0 < k ∧ (∀ i < k, β i ≠ ⊤) ∧ ∀ i < k, ∀ n : ℕ, β (k * n + i) = β i := (Iff.rfl)
theorem IsKCyclic.pos {k : ℕ} {β : BackbendSeq} (h : IsKCyclic k β) : 0 < k := h.1
theorem IsKCyclic.mod_eq {k : ℕ} {β : BackbendSeq} (h : IsKCyclic k β) (m : ℕ) :
    β m = β (m % k) := by
  have hm : k * (m / k) + m % k = m := Nat.div_add_mod m k
  rw [← hm, h.2.2 (m % k) (Nat.mod_lt m h.1) (m / k)]; simp
theorem IsKCyclic.ne_top {k : ℕ} {β : BackbendSeq} (h : IsKCyclic k β) (m : ℕ) : β m ≠ ⊤ := by
  rw [h.mod_eq m]; exact h.2.1 (m % k) (Nat.mod_lt m h.1)
theorem IsKCyclic.add_period {k : ℕ} {β : BackbendSeq} (h : IsKCyclic k β) (m : ℕ) :
    β (m + k) = β m := by rw [h.mod_eq (m + k), h.mod_eq m, Nat.add_mod_right]
theorem IsKCyclic.mul_add_eq {k : ℕ} {β : BackbendSeq} (h : IsKCyclic k β) (n m : ℕ) :
    β (k * n + m) = β m := by rw [h.mod_eq (k * n + m), h.mod_eq m, Nat.mul_add_mod]
theorem isKCyclic_orientedBackbend {k : ℕ} (hk : 0 < k) : IsKCyclic k orientedBackbend :=
  ⟨hk, fun _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩
theorem isKCyclic_constBackbend {k : ℕ} (hk : 0 < k) (b : ℕ) : IsKCyclic k (constBackbend b) :=
  ⟨hk, fun _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩
theorem isOneCyclic_iff {β : BackbendSeq} : IsKCyclic 1 β ↔ ∃ b : ℕ, β = constBackbend b := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ isKCyclic_constBackbend Nat.one_pos b⟩
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (h.ne_top 0)
  refine ⟨b, funext fun n ↦ ?_⟩
  have hn := h.2.2 0 Nat.one_pos n; simp only [one_mul, add_zero] at hn; rw [hn, ← hb]; rfl

/-- Maximum finite value $\max_{0 \le i < k} \beta_i$ of a $k$-cyclic backbend sequence. -/
def kCyclicMax (k : ℕ) (β : BackbendSeq) : ℕ := (Finset.range k).sup fun i ↦ (β i).toNat
theorem IsKCyclic.toNat_le_kCyclicMax {k : ℕ} {β : BackbendSeq} (h : IsKCyclic k β) (m : ℕ) :
    (β m).toNat ≤ kCyclicMax k β := by
  rw [h.mod_eq m]
  exact Finset.le_sup (f := fun i ↦ (β i).toNat) (Finset.mem_range.mpr (Nat.mod_lt m h.1))

/-- Convergence of $\tilde{\beta}$ to a $k$-cyclic backbend sequence $\beta$. -/
def ConvergesToKCyclic (k : ℕ) (βtilde β : BackbendSeq) : Prop :=
  IsKCyclic k β ∧ ∀ i < k, Tendsto (fun n : ℕ ↦ βtilde (k * n + i)) atTop (𝓝 (β i))
theorem convergesToKCyclic_def (k : ℕ) (βtilde β : BackbendSeq) :
    ConvergesToKCyclic k βtilde β =
      (IsKCyclic k β ∧ ∀ i < k, Tendsto (fun n : ℕ ↦ βtilde (k * n + i)) atTop (𝓝 (β i))) := (rfl)
@[simp, grind =] theorem convergesToKCyclic_iff {k : ℕ} {βtilde β : BackbendSeq} :
    ConvergesToKCyclic k βtilde β ↔
      IsKCyclic k β ∧ ∀ i < k, Tendsto (fun n : ℕ ↦ βtilde (k * n + i)) atTop (𝓝 (β i)) :=
  (Iff.rfl)
theorem convergesToKCyclic_iff_eventually_eq {k : ℕ} {βtilde β : BackbendSeq} :
    ConvergesToKCyclic k βtilde β ↔
      IsKCyclic k β ∧ ∃ nStar : ℕ, 0 < nStar ∧ ∀ m ≥ k * nStar, βtilde m = β m := by
  refine ⟨fun ⟨hβ, htend⟩ ↦ ⟨hβ, ?_⟩, fun ⟨hβ, nStar, _, heq⟩ ↦ ⟨hβ, fun i hi ↦ ?_⟩⟩
  · have hev : ∀ i ∈ Finset.range k, ∀ᶠ n : ℕ in atTop, βtilde (k * n + i) = β i := fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi
      simpa [ENat.nhds_eq_pure (hβ.2.1 i hi'), tendsto_pure] using htend i hi'
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Filter.eventually_all_finset _).mpr hev)
    refine ⟨N + 1, Nat.succ_pos N, fun m hm ↦ ?_⟩
    have hq : N ≤ m / k := by
      have h1 : N + 1 ≤ m / k := (Nat.le_div_iff_mul_le hβ.1).mpr (by linarith); omega
    have hr : m % k < k := Nat.mod_lt m hβ.1
    rw [← Nat.div_add_mod m k, hN (m / k) hq (m % k) (Finset.mem_range.mpr hr)]
    exact (hβ.2.2 (m % k) hr (m / k)).symm
  · rw [ENat.nhds_eq_pure (hβ.2.1 i hi), tendsto_pure]
    filter_upwards [eventually_ge_atTop nStar] with n hn
    rw [heq (k * n + i) ((Nat.mul_le_mul_left k hn).trans (Nat.le_add_right _ _)), hβ.2.2 i hi n]
theorem IsKCyclic.convergesToKCyclic_self {k : ℕ} {β : BackbendSeq} (h : IsKCyclic k β) :
    ConvergesToKCyclic k β β :=
  convergesToKCyclic_iff_eventually_eq.mpr ⟨h, 1, Nat.one_pos, fun _ _ ↦ rfl⟩

/-- Convergence from below of $\tilde{\beta}$ to a $k$-cyclic backbend sequence $\beta$. -/
def ConvergesFromBelowToKCyclic (k : ℕ) (βtilde β : BackbendSeq) : Prop :=
  ConvergesToKCyclic k βtilde β ∧ ∀ i < k, ∀ n : ℕ, βtilde (k * n + i) ≤ β i
theorem convergesFromBelowToKCyclic_def (k : ℕ) (βtilde β : BackbendSeq) :
    ConvergesFromBelowToKCyclic k βtilde β =
      (ConvergesToKCyclic k βtilde β ∧ ∀ i < k, ∀ n : ℕ, βtilde (k * n + i) ≤ β i) := (rfl)
@[simp, grind =] theorem convergesFromBelowToKCyclic_iff {k : ℕ} {βtilde β : BackbendSeq} :
    ConvergesFromBelowToKCyclic k βtilde β ↔
      ConvergesToKCyclic k βtilde β ∧ ∀ i < k, ∀ n : ℕ, βtilde (k * n + i) ≤ β i := (Iff.rfl)
theorem ConvergesFromBelowToKCyclic.le {k : ℕ} {βtilde β : BackbendSeq}
    (h : ConvergesFromBelowToKCyclic k βtilde β) : βtilde ≤ β := fun m ↦ by
  have hk := h.1.1.pos
  rw [← Nat.div_add_mod m k, h.1.1.mod_eq (k * (m / k) + m % k), Nat.mul_add_mod,
    Nat.mod_eq_of_lt (Nat.mod_lt m hk)]
  exact h.2 (m % k) (Nat.mod_lt m hk) (m / k)
theorem IsKCyclic.convergesFromBelowToKCyclic_self {k : ℕ} {β : BackbendSeq}
    (h : IsKCyclic k β) : ConvergesFromBelowToKCyclic k β β :=
  ⟨h.convergesToKCyclic_self, fun i hi n ↦ (h.2.2 i hi n).le⟩

/-- A sequence $\tilde{\beta}$ is $k$-cyclic in the limit if it converges to some $k$-cyclic
sequence $\beta$. -/
def IsKCyclicInLimit (k : ℕ) (βtilde : BackbendSeq) : Prop :=
  ∃ β, ConvergesToKCyclic k βtilde β
theorem isKCyclicInLimit_def (k : ℕ) (βtilde : BackbendSeq) :
    IsKCyclicInLimit k βtilde = ∃ β, ConvergesToKCyclic k βtilde β := (rfl)
@[simp, grind =] theorem isKCyclicInLimit_iff {k : ℕ} {βtilde : BackbendSeq} :
    IsKCyclicInLimit k βtilde ↔ ∃ β, ConvergesToKCyclic k βtilde β := (Iff.rfl)

/-- A sequence $\tilde{\beta}$ is $k$-cyclic in the limit from below if it converges from below to
some $k$-cyclic sequence $\beta$. -/
def IsKCyclicInLimitFromBelow (k : ℕ) (βtilde : BackbendSeq) : Prop :=
  ∃ β, ConvergesFromBelowToKCyclic k βtilde β
theorem isKCyclicInLimitFromBelow_def (k : ℕ) (βtilde : BackbendSeq) :
    IsKCyclicInLimitFromBelow k βtilde = ∃ β, ConvergesFromBelowToKCyclic k βtilde β := (rfl)
@[simp, grind =] theorem isKCyclicInLimitFromBelow_iff {k : ℕ} {βtilde : BackbendSeq} :
    IsKCyclicInLimitFromBelow k βtilde ↔ ∃ β, ConvergesFromBelowToKCyclic k βtilde β := (Iff.rfl)
theorem IsKCyclicInLimitFromBelow.isKCyclicInLimit {k : ℕ} {βtilde : BackbendSeq}
    (h : IsKCyclicInLimitFromBelow k βtilde) : IsKCyclicInLimit k βtilde :=
  let ⟨β, hβ⟩ := h; ⟨β, hβ.1⟩
theorem IsKCyclic.isKCyclicInLimitFromBelow {k : ℕ} {β : BackbendSeq} (h : IsKCyclic k β) :
    IsKCyclicInLimitFromBelow k β := ⟨β, h.convergesFromBelowToKCyclic_self⟩
theorem isOneCyclicInLimit_iff {βtilde : BackbendSeq} :
    IsKCyclicInLimit 1 βtilde ↔ ∃ b : ℕ, Tendsto βtilde atTop (𝓝 (b : ℕ∞)) := by
  refine ⟨fun ⟨β, hβ, htend⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ⟨constBackbend b, ?_⟩⟩
  · obtain ⟨b, rfl⟩ := isOneCyclic_iff.mp hβ; exact ⟨b, by simpa using htend 0 Nat.one_pos⟩
  · refine ⟨isKCyclic_constBackbend Nat.one_pos b, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; simpa using hb

/-- Step-increment bound $\beta_{i + 1} \le \beta_i + 1$ for all $0 \le i < k$. -/
def HasStepBound (k : ℕ) (β : BackbendSeq) : Prop := ∀ i < k, β (i + 1) ≤ β i + 1
theorem hasStepBound_def (k : ℕ) (β : BackbendSeq) :
    HasStepBound k β = ∀ i < k, β (i + 1) ≤ β i + 1 := (rfl)
@[simp, grind =] theorem hasStepBound_iff {k : ℕ} {β : BackbendSeq} :
    HasStepBound k β ↔ ∀ i < k, β (i + 1) ≤ β i + 1 := (Iff.rfl)
theorem HasStepBound.succ_le_of_isKCyclic {k : ℕ} {β : BackbendSeq} (hcyc : IsKCyclic k β)
    (hstep : HasStepBound k β) (m : ℕ) : β (m + 1) ≤ β m + 1 := by
  have hr : m % k < k := Nat.mod_lt m hcyc.pos
  rw [hcyc.mod_eq (m + 1), hcyc.mod_eq m,
    show β ((m + 1) % k) = β (m % k + 1) by rw [hcyc.mod_eq (m % k + 1), Nat.mod_add_mod]]
  exact hstep (m % k) hr
theorem HasStepBound.sub_toNat_mono {k : ℕ} {β : BackbendSeq} (hcyc : IsKCyclic k β)
    (hstep : HasStepBound k β) {m l : ℕ} (hml : m ≤ l) :
    (m : ℤ) - ((β m).toNat : ℤ) ≤ (l : ℤ) - ((β l).toNat : ℤ) := by
  refine monotone_nat_of_le_succ (f := fun n : ℕ ↦ (n : ℤ) - ((β n).toNat : ℤ)) (fun n ↦ ?_) hml
  have hle := hstep.succ_le_of_isKCyclic hcyc n
  rw [← ENat.natCast_toNat (hcyc.ne_top (n + 1)), ← ENat.natCast_toNat (hcyc.ne_top n)] at hle
  norm_cast at hle; omega

end BackbendPathsAndSeqs

/-! ### 4. Symmetries, Height Bounds, Box Reachability, and Path Surgery -/

section PathSurgery

/-- Invariance of `IsBackbendPathFromTo` under graph automorphisms preserving `bccLastCoord d`. -/
theorem isBackbendPathFromTo_map_iso_iff {d : ℕ} {β : BackbendSeq} {Vhat : Set (BCCVertex d)}
    {x y : BCCVertex d} {π : List (BCCVertex d)} (φ : bccGraph d ≃g bccGraph d)
    (hφ : ∀ z, bccLastCoord d (φ z) = bccLastCoord d z) :
    IsBackbendPathFromTo β (φ '' Vhat) (φ x) (φ y) (π.map φ) ↔
      IsBackbendPathFromTo β Vhat x y π := by
  simp only [isBackbendPathFromTo_iff, hφ x, isBCCPath_map_iso_iff φ,
    List.head?_map, List.getLast?_map, List.length_map]
  have hhead : Option.map (⇑φ) π.head? = some (φ x) ↔ π.head? = some x := by
    cases π.head? <;> simp [φ.injective.eq_iff]
  have hlast : Option.map (⇑φ) π.getLast? = some (φ y) ↔ π.getLast? = some y := by
    cases π.getLast? <;> simp [φ.injective.eq_iff]
  rw [hhead, hlast]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rw [bccRecordLevel_map_of_lastCoord_eq hφ, List.getElem_map, hφ]

theorem isOpenBackbendPathFromTo_bccBondIsoMap_iff {d : ℕ} {ω : BCCBondConfig d}
    {β : BackbendSeq} {Vhat : Set (BCCVertex d)} {x y : BCCVertex d} {π : List (BCCVertex d)}
    (φ : bccGraph d ≃g bccGraph d) (hφ : ∀ z, bccLastCoord d (φ z) = bccLastCoord d z) :
    IsOpenBackbendPathFromTo (bccBondIsoMap φ ω) β Vhat x y π ↔
      IsOpenBackbendPathFromTo ω β (φ '' Vhat) (φ x) (φ y) (π.map φ) := by
  rw [isOpenBackbendPathFromTo_iff, isOpenBackbendPathFromTo_iff,
    isBackbendPathFromTo_map_iso_iff φ hφ, isOpenBCCPath_bccBondIsoMap_iff φ]

/-- Horizontal translation invariance of `IsBackbendPathFromTo` for arbitrary $\beta$. -/
theorem isBackbendPathFromTo_map_add_of_lastCoord_zero {d : ℕ} {β : BackbendSeq}
    {Vhat : Set (BCCVertex d)} {x y v : BCCVertex d} (hv : bccLastCoord d v = 0)
    {π : List (BCCVertex d)} :
    IsBackbendPathFromTo β (bccTranslateSet Vhat v) (x + v) (y + v) (π.map (· + v)) ↔
      IsBackbendPathFromTo β Vhat x y π := by
  rw [bccTranslateSet_def, ← coe_bccTranslateIso v, ← bccTranslateIso_apply v x,
    ← bccTranslateIso_apply v y]
  exact isBackbendPathFromTo_map_iso_iff (bccTranslateIso v) fun z ↦ by simp [hv]

theorem isOpenBackbendPathFromTo_bccBondShift_of_lastCoord_zero {d : ℕ} {ω : BCCBondConfig d}
    {β : BackbendSeq} {Vhat : Set (BCCVertex d)} {x y v : BCCVertex d} (hv : bccLastCoord d v = 0)
    {π : List (BCCVertex d)} :
    IsOpenBackbendPathFromTo (bccBondShift v ω) β Vhat x y π ↔
      IsOpenBackbendPathFromTo ω β (bccTranslateSet Vhat v) (x + v) (y + v) (π.map (· + v)) := by
  rw [bccTranslateSet_def, ← coe_bccTranslateIso v, ← bccTranslateIso_apply v x,
    ← bccTranslateIso_apply v y]
  exact isOpenBackbendPathFromTo_bccBondIsoMap_iff (bccTranslateIso v) fun z ↦ by simp [hv]

/-- Vertical $k$-cyclic translation invariance of `IsBackbendPathFromTo`. -/
theorem isBackbendPathFromTo_map_add_of_isKCyclic {d k : ℕ} {β : BackbendSeq}
    (hcyc : IsKCyclic k β) {Vhat : Set (BCCVertex d)} {x y v : BCCVertex d}
    (hx : 0 ≤ bccLastCoord d x) (hv0 : 0 ≤ bccLastCoord d v) (hvdvd : (k : ℤ) ∣ bccLastCoord d v)
    {π : List (BCCVertex d)} :
    IsBackbendPathFromTo β (bccTranslateSet Vhat v) (x + v) (y + v) (π.map (· + v)) ↔
      IsBackbendPathFromTo β Vhat x y π := by
  obtain ⟨q, hq⟩ := hvdvd
  have hq0 : 0 ≤ q := by
    by_contra! h
    have : (k : ℤ) * q < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hcyc.pos) h
    omega
  have hv_eq : bccLastCoord d v = ((k * q.toNat : ℕ) : ℤ) := by
    rw [hq, Nat.cast_mul, Int.toNat_of_nonneg hq0]
  have hhead : Option.map (· + v) π.head? = some (x + v) ↔ π.head? = some x := by
    cases π.head? <;> simp
  have hlast : Option.map (· + v) π.getLast? = some (y + v) ↔ π.getLast? = some y := by
    cases π.getLast? <;> simp
  simp only [isBackbendPathFromTo_iff, isBCCPath_map_add_iff v, List.head?_map, List.getLast?_map,
    List.length_map, hhead, hlast, map_add, add_nonneg hx hv0, hx, true_and]
  refine and_congr_right fun hpath ↦ and_congr_right fun hhd ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  rw [bccRecordLevel_map_add hpath.1 v i, List.getElem_map, map_add, add_sub_add_right_eq_sub]
  have hrec0 : 0 ≤ bccRecordLevel π i := bccRecordLevel_nonneg hhd hx i
  have htoNat : (bccRecordLevel π i + bccLastCoord d v).toNat =
      k * q.toNat + (bccRecordLevel π i).toNat := by omega
  rw [htoNat, hcyc.mul_add_eq]

theorem isOpenBackbendPathFromTo_bccBondShift_of_isKCyclic {d k : ℕ} {ω : BCCBondConfig d}
    {β : BackbendSeq} (hcyc : IsKCyclic k β) {Vhat : Set (BCCVertex d)} {x y v : BCCVertex d}
    (hx : 0 ≤ bccLastCoord d x) (hv0 : 0 ≤ bccLastCoord d v) (hvdvd : (k : ℤ) ∣ bccLastCoord d v)
    {π : List (BCCVertex d)} :
    IsOpenBackbendPathFromTo (bccBondShift v ω) β Vhat x y π ↔
      IsOpenBackbendPathFromTo ω β (bccTranslateSet Vhat v) (x + v) (y + v) (π.map (· + v)) := by
  rw [isOpenBackbendPathFromTo_iff, isOpenBackbendPathFromTo_iff,
    isBackbendPathFromTo_map_add_of_isKCyclic hcyc hx hv0 hvdvd, isOpenBCCPath_bccBondShift_iff v]

/-- Maximum-height bound from endpoint for a $k$-cyclic $\beta$-backbend path: every vertex $z$ on
a path ending at $y$ satisfies $z_d \le y_d + \max_{0 \le i < k} \beta_i$. -/
theorem IsBackbendPathFromTo.bccLastCoord_le_end_add_kCyclicMax {d k : ℕ} {β : BackbendSeq}
    (hcyc : IsKCyclic k β) {Vhat : Set (BCCVertex d)} {x y : BCCVertex d}
    {π : List (BCCVertex d)} (h : IsBackbendPathFromTo β Vhat x y π) {z : BCCVertex d}
    (hz : z ∈ π) :
    bccLastCoord d z ≤ bccLastCoord d y + (kCyclicMax k β : ℤ) := by
  rw [isBackbendPathFromTo_iff] at h
  have hne : π ≠ [] := h.2.1.1
  let n : ℕ := π.length - 1
  have hn : n < π.length := Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos
  have hπn : π[n] = y := by
    have hlast := h.2.2.2.1
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
    rw [← hlast, List.getLast_eq_getElem]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  have hj_le : bccLastCoord d π[j] ≤ bccRecordLevel π n :=
    (le_bccRecordLevel_iff hne).mpr ⟨j, hj, by omega, le_rfl⟩
  have hret := h.2.2.2.2 n hn; rw [hπn] at hret
  rw [← ENat.natCast_toNat (hcyc.ne_top (bccRecordLevel π n).toNat), Nat.cast_le] at hret
  have hmax := hret.trans (hcyc.toNat_le_kCyclicMax _)
  have hy_le : bccLastCoord d y ≤ bccRecordLevel π n := hπn ▸ bccLastCoord_le_bccRecordLevel hn
  omega

private lemma isBackbendPathFromTo_oriented_ofFn {d n : ℕ} {Vhat : Set (BCCVertex d)}
    {z : BCCVertex d} (v : Fin (n + 1) → BCCVertex d)
    (hlc : ∀ t : Fin (n + 1), bccLastCoord d (v t) = (t.1 : ℤ))
    (hmem : ∀ t : Fin (n + 1), v t ∈ Vhat)
    (hadj : ∀ (t : ℕ) (ht : t + 1 < n + 1), (bccGraph d).Adj (v ⟨t, by omega⟩) (v ⟨t + 1, ht⟩))
    (hv0 : v ⟨0, Nat.succ_pos n⟩ = 0) (hvn : v ⟨n, Nat.lt_succ_self n⟩ = z) :
    IsBackbendPathFromTo orientedBackbend Vhat 0 z (List.ofFn v) ∧
      ∀ (i : ℕ) (hi : i < (List.ofFn v).length - 1),
        0 ≤ bccLastCoord d (List.ofFn v)[i] ∧ bccLastCoord d (List.ofFn v)[i] < (n : ℤ) := by
  let π : List (BCCVertex d) := List.ofFn v
  have hpath : IsBCCPath Vhat π := by
    refine ⟨by simp [π], ?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]; intro a b hab
      have := congrArg (bccLastCoord d) hab; rw [hlc, hlc] at this
      exact Fin.ext (by exact_mod_cast this)
    · intro x hx; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx; exact hmem t
    · rw [List.isChain_iff_getElem]; intro t ht
      simp only [π, List.getElem_ofFn]; exact hadj t (by simpa [π] using ht)
  have hhead : π.head? = some 0 := by
    rw [List.head?_eq_some_head hpath.1, Option.some.injEq, List.head_eq_getElem_zero]
    simpa [π] using hv0
  have hlast : π.getLast? = some z := by
    rw [List.getLast?_eq_some_getLast hpath.1, Option.some.injEq, List.getLast_eq_getElem]
    change (List.ofFn v)[(List.ofFn v).length - 1] = z
    rw [List.getElem_ofFn]; convert hvn; simp
  refine ⟨isBackbendPathFromTo_iff.mpr ⟨by simp, hpath, hhead, hlast, fun i hi ↦ ?_⟩,
    fun i hi ↦ ?_⟩
  · have hrec : bccRecordLevel π i = (i : ℤ) := by
      refine le_antisymm ((bccRecordLevel_le_iff hpath.1).mpr fun j hj hji ↦ ?_)
        ((le_bccRecordLevel_iff hpath.1).mpr ⟨i, hi, le_rfl, ?_⟩)
      · simp only [π, List.getElem_ofFn, hlc]; exact_mod_cast hji
      · simp only [π, List.getElem_ofFn, hlc]; exact le_rfl
    have hget : bccLastCoord d π[i] = (i : ℤ) := by simp only [π, List.getElem_ofFn, hlc]
    rw [hrec, hget, sub_self]; exact bot_le
  · simp only [List.length_ofFn, List.getElem_ofFn, hlc] at hi ⊢
    exact ⟨Nat.cast_nonneg _, by omega⟩

/-- Target vertex $(0, \dots, 0, 2 m)$ on the vertical axis. -/
def bccVertTarget (d m : ℕ) : BCCVertex d :=
  bccEvenVertex fun i ↦ if i.1 = d - 1 then (m : ℤ) else 0
@[simp, grind =] theorem bccVertTarget_val_apply (d m : ℕ) (i : Fin d) :
    (bccVertTarget d m).1 i = if i.1 = d - 1 then 2 * (m : ℤ) else 0 := by
  rw [bccVertTarget, bccEvenVertex_val_apply]; split_ifs <;> ring
theorem bccLastCoord_bccVertTarget {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    bccLastCoord d (bccVertTarget d m) = 2 * (m : ℤ) := by
  rw [bccLastCoord_of_pos hd, bccVertTarget_val_apply]; simp

/-- Step vertex along the alternating vertical zigzag path at height $j$. -/
def bccVertZigzagVertex (d j : ℕ) : BCCVertex d :=
  ⟨fun i ↦ if i.1 < d - 1 then ((j % 2 : ℕ) : ℤ) else (j : ℤ),
    mem_bccSubgroup.mpr fun i k ↦ by split_ifs <;> omega⟩
@[simp, grind =] theorem bccVertZigzagVertex_val_apply (d j : ℕ) (i : Fin d) :
    (bccVertZigzagVertex d j).1 i = if i.1 < d - 1 then ((j % 2 : ℕ) : ℤ) else (j : ℤ) := (rfl)

/-- Alternating vertical oriented path from $0$ to `bccVertTarget d m` of length $2 m + 1$. -/
def bccVertZigzagPath (d m : ℕ) : List (BCCVertex d) :=
  List.ofFn fun j : Fin (2 * m + 1) ↦ bccVertZigzagVertex d j.1
theorem bccVertZigzagPath_length (d m : ℕ) : (bccVertZigzagPath d m).length = 2 * m + 1 := by
  simp [bccVertZigzagPath]

/-- The alternating vertical zigzag path is an oriented path in $\mathbb{Q}_l^e$ ($d \ge 1$,
$e \ge 1$, $l \ge 1$) whose non-final vertices all lie strictly below height $2 m$. -/
theorem isBackbendPathFromTo_bccVertZigzagPath {d e l : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hl : 1 ≤ l)
    (m : ℕ) :
    IsBackbendPathFromTo orientedBackbend (bccHalfSlab d e l) 0 (bccVertTarget d m)
        (bccVertZigzagPath d m) ∧
      ∀ (i : ℕ) (hi : i < (bccVertZigzagPath d m).length - 1),
        0 ≤ bccLastCoord d (bccVertZigzagPath d m)[i] ∧
          bccLastCoord d (bccVertZigzagPath d m)[i] < 2 * (m : ℤ) := by
  simpa [bccVertZigzagPath] using isBackbendPathFromTo_oriented_ofFn
    (fun j : Fin (2 * m + 1) ↦ bccVertZigzagVertex d j.1)
    (fun j ↦ by rw [bccLastCoord_of_pos hd, bccVertZigzagVertex_val_apply]; simp)
    (fun j ↦ mem_bccHalfSlab_iff.mpr ⟨fun i hi ↦ by
      rw [bccVertZigzagVertex_val_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))),
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (show j.1 % 2 ≤ 1 by omega).trans hl,
      by rw [bccLastCoord_of_pos hd, bccVertZigzagVertex_val_apply]; simp⟩)
    (fun t _ ↦ (bccGraph_adj_of_pos hd).mpr fun k ↦ by
      simp only [bccVertZigzagVertex_val_apply]; split_ifs
      · have hm : (t % 2 = 0 ∧ (t + 1) % 2 = 1) ∨ (t % 2 = 1 ∧ (t + 1) % 2 = 0) := by omega
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      · rw [show (t : ℤ) - ((t + 1 : ℕ) : ℤ) = -1 by push_cast; ring]; simp)
    (BCCVertex.ext fun i ↦ by simp [bccVertZigzagVertex_val_apply])
    (BCCVertex.ext fun i ↦ by
      simp only [bccVertZigzagVertex_val_apply, bccVertTarget_val_apply]
      by_cases hi : i.1 < d - 1
      · simp [hi, show i.1 ≠ d - 1 by omega]
      · simp [show i.1 = d - 1 by omega])

theorem bondMeasure_real_isOpenBCCPath_bccVertZigzagPath {d e l : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hl : 1 ≤ l) (m : ℕ) (p : unitInterval) :
    ((bccGraph d).bondMeasure p).real
        {ω | IsOpenBCCPath ω (bccHalfSlab d e l) (bccVertZigzagPath d m)} = (p : ℝ) ^ (2 * m) := by
  simpa [bccVertZigzagPath_length] using
    bondMeasure_real_isOpenBCCPath (isBackbendPathFromTo_bccVertZigzagPath hd he hl m).1.2.1 p

private lemma exists_unitStepWalk_in_Icc {lo hi : ℤ} (hstep : lo < hi) (n : ℕ) :
    ∀ s a : ℤ, lo ≤ s → s ≤ hi → lo ≤ a → a ≤ hi → |a - s| ≤ (n : ℤ) →
      (a - s) % 2 = (n : ℤ) % 2 →
      ∃ f : ℕ → ℤ, f 0 = s ∧ f n = a ∧ (∀ t < n, |f (t + 1) - f t| = 1) ∧
        (∀ t ≤ n, lo ≤ f t ∧ f t ≤ hi) := by
  induction n with
  | zero =>
    intro s a hls hsh _ _ habs _
    have heq : a = s := sub_eq_zero.mp (by simpa using habs)
    exact ⟨fun _ ↦ s, rfl, heq.symm, fun t ht ↦ by omega, fun _ _ ↦ ⟨hls, hsh⟩⟩
  | succ n ih =>
    intro s a hls hsh hla hah habs hpar
    have hex_next : ∃ s' : ℤ, |s' - s| = 1 ∧ lo ≤ s' ∧ s' ≤ hi ∧ |a - s'| ≤ (n : ℤ) := by
      rcases lt_trichotomy s a with hlt | rfl | hgt
      · refine ⟨s + 1, by simp, by omega, by omega, ?_⟩
        rw [abs_of_nonneg (by omega)] at habs ⊢; omega
      · have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
        by_cases hlt : s < hi
        · exact ⟨s + 1, by simp, by omega, by omega,
            by rw [show s - (s + 1) = -1 by ring, abs_neg, abs_one]; exact hn1⟩
        · exact ⟨s - 1, by simp, by omega, by omega,
            by rw [show s - (s - 1) = 1 by ring, abs_one]; exact hn1⟩
      · refine ⟨s - 1, by simp, by omega, by omega, ?_⟩
        rw [abs_of_neg (by omega)] at habs; rw [abs_of_nonpos (by omega)]; omega
    obtain ⟨s', hs'step, hls', hs'h, habs'⟩ := hex_next
    have hpar' : (a - s') % 2 = (n : ℤ) % 2 := by
      rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hs'step with h | h <;> omega
    obtain ⟨g, hg0, hgn, hgstep, hgbnd⟩ := ih s' a hls' hs'h hla hah habs' hpar'
    refine ⟨fun t ↦ match t with | 0 => s | t + 1 => g t, rfl, hgn, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · cases t with
      | zero => simpa [hg0] using hs'step
      | succ t => exact hgstep t (Nat.lt_of_succ_lt_succ ht)
    · cases t with
      | zero => exact ⟨hls, hsh⟩
      | succ t => exact hgbnd t (Nat.le_of_succ_le_succ ht)

/-- **Finite oriented box reachability**: in any integer rectangular box containing $0$ with
nontrivial spatial intervals ($lo_i \le 0 \le hi_i$ and $lo_i < hi_i$ for $i < d - 1$), every
vertex $z$ in the box with $|z_i| \le z_d$ is reached from $0$ by an oriented path inside the box
whose non-final vertices all lie strictly below $z_d$. -/
theorem exists_orientedPath_in_bccRectBox {d : ℕ} (hd : 1 ≤ d) {lo hi : Fin d → ℤ}
    (hsp : ∀ i : Fin d, i.1 < d - 1 → lo i ≤ 0 ∧ 0 ≤ hi i ∧ lo i < hi i)
    (hvert0 : lo ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ≤ 0)
    {z : BCCVertex d} (hz_box : z ∈ bccRectBox lo hi) (hz0 : 0 ≤ bccLastCoord d z)
    (hcone : ∀ i : Fin d, i.1 < d - 1 → |z.1 i| ≤ bccLastCoord d z) :
    ∃ π : List (BCCVertex d),
      IsBackbendPathFromTo orientedBackbend (bccRectBox lo hi) 0 z π ∧
        ∀ (i : ℕ) (hi_lt : i < π.length - 1), bccLastCoord d π[i] < bccLastCoord d z := by
  let n : ℕ := (bccLastCoord d z).toNat
  have hn_eq : (n : ℤ) = bccLastCoord d z := Int.toNat_of_nonneg hz0
  have hwalk : ∀ i : Fin (d - 1), ∃ f : ℕ → ℤ, f 0 = 0 ∧ f n = z.1 ⟨i.1, by omega⟩ ∧
      (∀ t < n, |f (t + 1) - f t| = 1) ∧
      (∀ t ≤ n, lo ⟨i.1, by omega⟩ ≤ f t ∧ f t ≤ hi ⟨i.1, by omega⟩) := fun i ↦ by
    have hi_sp := hsp ⟨i.1, by omega⟩ i.2
    have hzb := (mem_bccRectBox_iff.mp hz_box) ⟨i.1, by omega⟩
    have hpar : (z.1 ⟨i.1, by omega⟩ - 0) % 2 = (n : ℤ) % 2 := by
      rw [sub_zero, hn_eq, bccLastCoord_of_pos hd]
      exact mem_bccSubgroup.mp z.2 ⟨i.1, by omega⟩ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    exact exists_unitStepWalk_in_Icc hi_sp.2.2 n 0 (z.1 ⟨i.1, by omega⟩)
      hi_sp.1 hi_sp.2.1 hzb.1 hzb.2 (by simpa [hn_eq] using hcone ⟨i.1, by omega⟩ i.2) hpar
  choose f hf0 hfn hfstep hfbnd using hwalk
  have hfpar : ∀ (i : Fin (d - 1)) (t : ℕ), t ≤ n → f i t % 2 = (t : ℤ) % 2 := fun i t ↦ by
    induction t with
    | zero => intro _; simp [hf0 i]
    | succ t ih =>
      intro ht
      have hp := ih (Nat.le_of_succ_le ht)
      rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp
          (hfstep i t (Nat.lt_of_succ_le ht)) with h | h <;> omega
  let v : Fin (n + 1) → BCCVertex d := fun t ↦
    ⟨fun i ↦ if h : i.1 < d - 1 then f ⟨i.1, h⟩ t.1 else (t.1 : ℤ),
      mem_bccSubgroup.mpr fun i j ↦ by
        have ht : t.1 ≤ n := Nat.lt_succ_iff.mp t.2
        by_cases hi : i.1 < d - 1 <;> by_cases hj : j.1 < d - 1 <;>
          simp [hi, hj, hfpar _ t.1 ht]⟩
  have hmain := isBackbendPathFromTo_oriented_ofFn (Vhat := bccRectBox lo hi) v
    (fun t ↦ by rw [bccLastCoord_of_pos hd]; simp [v])
    (fun t ↦ mem_bccRectBox_iff.mpr fun i ↦ by
      by_cases hi : i.1 < d - 1
      · simpa [v, hi] using hfbnd ⟨i.1, hi⟩ t.1 (Nat.lt_succ_iff.mp t.2)
      · have hieq : i = ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        subst hieq
        have hzhi := ((mem_bccRectBox_iff.mp hz_box) ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩).2
        rw [← bccLastCoord_of_pos hd] at hzhi
        simp only [v, Nat.lt_irrefl, ↓reduceDIte]
        exact ⟨hvert0.trans (Nat.cast_nonneg _), by omega⟩)
    (fun t ht ↦ (bccGraph_adj_of_pos hd).mpr fun i ↦ by
      by_cases hi : i.1 < d - 1
      · simp only [v, hi, ↓reduceDIte]; rw [abs_sub_comm]; exact hfstep ⟨i.1, hi⟩ t (by omega)
      · simp only [v, hi, ↓reduceDIte]
        rw [show (t : ℤ) - ((t + 1 : ℕ) : ℤ) = -1 by push_cast; ring]; simp)
    (BCCVertex.ext fun i ↦ by by_cases hi : i.1 < d - 1 <;> simp [v, hi, hf0])
    (BCCVertex.ext fun i ↦ by
      by_cases hi : i.1 < d - 1
      · simpa [v, hi] using hfn ⟨i.1, hi⟩
      · have hieq : i = ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        subst hieq; simp only [v, Nat.lt_irrefl, ↓reduceDIte, hn_eq, bccLastCoord_of_pos hd])
  exact ⟨List.ofFn v, hmain.1, fun i hi ↦ hn_eq ▸ (hmain.2 i hi).2⟩

/-- Box reachability specialized to spatial boxes in $[-2 r, 2 r]^{d - 1}$ and heights
$z_d \ge 2 r$ (covering $(-r, r)$, $(0, 2 r)$, and $(-2 r, 0)$). -/
theorem exists_orientedPath_in_bccRectBox_of_width_le {d r : ℕ} (hd : 1 ≤ d) {lo hi : Fin d → ℤ}
    (hsp : ∀ i : Fin d, i.1 < d - 1 →
      -(2 * (r : ℤ)) ≤ lo i ∧ lo i ≤ 0 ∧ 0 ≤ hi i ∧ hi i ≤ 2 * (r : ℤ) ∧ lo i < hi i)
    (hvert0 : lo ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ ≤ 0)
    {z : BCCVertex d} (hz_box : z ∈ bccRectBox lo hi) (hzr : 2 * (r : ℤ) ≤ bccLastCoord d z) :
    ∃ π : List (BCCVertex d),
      IsBackbendPathFromTo orientedBackbend (bccRectBox lo hi) 0 z π ∧
        ∀ (i : ℕ) (hi_lt : i < π.length - 1), bccLastCoord d π[i] < bccLastCoord d z :=
  exists_orientedPath_in_bccRectBox hd
    (fun i hi ↦ ⟨(hsp i hi).2.1, (hsp i hi).2.2.1, (hsp i hi).2.2.2.2⟩)
    hvert0 hz_box (by omega) fun i hi ↦ by
      have hb := (mem_bccRectBox_iff.mp hz_box) i; have hs := hsp i hi
      rw [abs_le]; exact ⟨by omega, by omega⟩

/-- Positive probability of the all-open event on `bccFinBox lo hi`. -/
theorem bondMeasure_real_allEdgesOpen_bccFinBox_pos {d : ℕ} (lo hi : Fin d → ℤ)
    {p : unitInterval} (hp : 0 < (p : ℝ)) :
    0 < ((bccGraph d).bondMeasure p).real
      {ω | ∀ e ∈ bccInducedEdges (bccFinBox lo hi), ω e = true} := by
  rw [bondMeasure_real_forall_open]; exact pow_pos hp _

/-- **Loop-erased concatenation with an oriented path**: concatenating an open $\beta$-backbend
path $\pi_1$ from $x$ to $y$ with an open oriented path $\pi_2$ from $y$ to $z$ yields an open
$\beta$-backbend path from $x$ to $z$ inside $V_1 \cup V_2$. -/
theorem exists_openBackbendPath_concat_oriented {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {V₁ V₂ Vhat : Set (BCCVertex d)} (hV₁ : V₁ ⊆ Vhat) (hV₂ : V₂ ⊆ Vhat)
    {x y z : BCCVertex d} {π₁ π₂ : List (BCCVertex d)}
    (h₁ : IsOpenBackbendPathFromTo ω β V₁ x y π₁)
    (h₂ : IsOpenBackbendPathFromTo ω orientedBackbend V₂ y z π₂) :
    ∃ π : List (BCCVertex d),
      IsOpenBackbendPathFromTo ω β Vhat x z π ∧
        (∀ u ∈ π, u ∈ π₁ ∨ u ∈ π₂) ∧
        ((∀ u ∈ π₁, bccLastCoord d u < bccLastCoord d z) →
          ∀ (i : ℕ) (hi : i < π.length - 1), bccLastCoord d π[i] < bccLastCoord d z) := by
  classical
  have hne₁ : π₁ ≠ [] := h₁.1.2.1.1
  have hne₂ : π₂ ≠ [] := h₂.1.2.1.1
  have hy_mem₁ : y ∈ π₁ := List.mem_of_getLast? h₁.1.2.2.2.1
  have hπ₂_0 : π₂[0]'(List.length_pos_iff.mpr hne₂) = y := by
    cases π₂ with | nil => contradiction | cons a xs => simpa using h₂.1.2.2.1
  let S : Finset (Fin π₂.length) := Finset.univ.filter fun j ↦ π₂[j.1] ∈ π₁
  have hS : S.Nonempty :=
    ⟨⟨0, List.length_pos_iff.mpr hne₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hπ₂_0]⟩⟩
  let j₀ : Fin π₂.length := S.max' hS
  have hj₀_max : ∀ j : Fin π₂.length, π₂[j.1] ∈ π₁ → j.1 ≤ j₀.1 := fun j hj ↦
    Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  obtain ⟨i₀, hi₀, hmatch⟩ := List.getElem_of_mem (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  let L : List (BCCVertex d) := π₁.take (i₀ + 1)
  let R : List (BCCVertex d) := π₂.drop (j₀.1 + 1)
  let π : List (BCCVertex d) := L ++ R
  have hL_len : L.length = i₀ + 1 := by simp [L, Nat.min_eq_left (Nat.succ_le_of_lt hi₀)]
  have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL_pre : L <+: π₁ := List.take_prefix _ _
  have hR_suf : R <:+ π₂ := List.drop_suffix _ _
  have hR_len : R.length = π₂.length - (j₀.1 + 1) := List.length_drop
  have hπ_len : π.length = i₀ + 1 + (π₂.length - (j₀.1 + 1)) := by
    rw [List.length_append, hL_len, hR_len]
  have hL_last : L.getLast hL_ne = π₁[i₀] := by rw [List.getLast_eq_getElem]; simp [L, hL_len]
  have hmem_sub : ∀ u ∈ π, u ∈ π₁ ∨ u ∈ π₂ := fun u hu ↦
    (List.mem_append.mp hu).elim (Or.inl ∘ List.mem_of_mem_take) (Or.inr ∘ List.mem_of_mem_drop)
  have hdisj : ∀ u ∈ L, u ∉ R := fun u huL huR ↦ by
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem huR
    have hgt : j₀.1 + 1 + t < π₂.length := by rw [hR_len] at ht; omega
    have hmem : π₂[j₀.1 + 1 + t] ∈ π₁ := by
      have : R[t] = π₂[j₀.1 + 1 + t] := List.getElem_drop
      rw [← this]; exact List.mem_of_mem_take huL
    have := hj₀_max ⟨j₀.1 + 1 + t, hgt⟩ hmem; dsimp at this; omega
  have hopen_chain : π.IsChain ((bccGraph d).bondOpenGraph ω).Adj := by
    refine List.isChain_append.mpr ⟨(List.isChain_append.mp (hL_pre.choose_spec ▸ h₁.2.2)).1,
      (List.isChain_append.mp (hR_suf.choose_spec ▸ h₂.2.2)).2.1, fun a ha b hb ↦ ?_⟩
    simp only [List.getLast?_eq_some_getLast hL_ne, Option.mem_def, Option.some.injEq] at ha
    subst ha
    have hR_ne : R ≠ [] := by intro h; simp [h] at hb
    have hj_lt : j₀.1 + 1 < π₂.length := by
      have : 0 < R.length := List.length_pos_iff.mpr hR_ne; omega
    have hb_eq : b = π₂[j₀.1 + 1] := by
      cases hR : R with
      | nil => exact False.elim (hR_ne hR)
      | cons c cs =>
        simp only [hR, List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
        have h0 : R[0]'(by rw [hR]; simp) = c := by simp [hR]
        rw [← h0]; exact List.getElem_drop
    rw [hL_last, hmatch, hb_eq]; exact List.IsChain.getElem h₂.2.2 j₀.1 hj_lt
  have hpath : IsBCCPath Vhat π :=
    ⟨List.append_ne_nil_of_left_ne_nil hL_ne R,
      List.nodup_append.mpr ⟨h₁.1.2.1.2.1.sublist (List.take_sublist _ _),
        h₂.1.2.1.2.1.sublist (List.drop_sublist _ _), fun a ha b hb hab ↦ hdisj a ha (hab ▸ hb)⟩,
      fun u hu ↦ (hmem_sub u hu).elim (fun h ↦ hV₁ (h₁.1.2.1.2.2.1 u h))
        (fun h ↦ hV₂ (h₂.1.2.1.2.2.1 u h)),
      hopen_chain.imp fun _ _ h ↦ ((bondOpenGraph_adj _ _ _ _).mp h).1⟩
  have hhead : π.head? = some x := by
    rw [List.head?_append_of_ne_nil L hL_ne]
    cases π₁ with | nil => contradiction | cons a xs => simpa [L] using h₁.1.2.2.1
  have hlast : π.getLast? = some z := by
    by_cases hR : R = []
    · have h0 : R.length = 0 := by simp [hR]
      have hj_eq : j₀.1 = π₂.length - 1 := by omega
      have hlast₂ := h₂.1.2.2.2.1
      rw [List.getLast?_eq_some_getLast hne₂, Option.some.injEq, List.getLast_eq_getElem] at hlast₂
      rw [show π = L by simp [π, hR], List.getLast?_eq_some_getLast hL_ne, hL_last, hmatch]
      congr 1; convert hlast₂
    · rw [List.getLast?_append_of_ne_nil L hR]
      have hRpos : 0 < R.length := List.length_pos_iff.mpr hR
      have hdrop : R.getLast? = π₂.getLast? := by
        rw [List.getLast?_eq_some_getLast hR, List.getLast?_eq_some_getLast hne₂, Option.some.injEq,
          List.getLast_eq_getElem, List.getLast_eq_getElem]
        have := List.getElem_drop (xs := π₂) (i := j₀.1 + 1) (j := R.length - 1)
          (h := by rw [hR_len]; omega)
        convert this using 2; omega
      rw [hdrop, h₂.1.2.2.2.1]
  have hback : IsBackbendPathFromTo β Vhat x z π := by
    refine isBackbendPathFromTo_iff.mpr ⟨h₁.1.1, hpath, hhead, hlast, fun i hi ↦ ?_⟩
    by_cases hiL : i < L.length
    · rw [bccRecordLevel_append_of_lt R hiL, ← bccRecordLevel_of_isPrefix hL_pre hiL,
        List.getElem_append_left hiL, List.getElem_take]
      exact (isBackbendPathFromTo_iff.mp h₁.1).2.2.2.2 i (by omega)
    · by_cases hd : 0 < d
      · have hor := h₂.1.bccLastCoord_eq_of_oriented hd
        let j : ℕ := j₀.1 + (i - i₀)
        have hj_lt : j < π₂.length := by omega
        have hπi : π[i] = π₂[j] := by
          rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
        have hrec_eq : bccRecordLevel π i = max (bccRecordLevel π₁ i₀) (bccLastCoord d π[i]) := by
          refine le_antisymm ((bccRecordLevel_le_iff hpath.1).mpr fun r hr hri ↦ ?_) (max_le ?_ ?_)
          · by_cases hrL : r < L.length
            · rw [List.getElem_append_left hrL, List.getElem_take]
              exact ((le_bccRecordLevel_iff hne₁).mpr ⟨r, by omega, by omega, le_rfl⟩).trans
                (le_max_left _ _)
            · have hrj : j₀.1 + (r - i₀) < π₂.length := by omega
              have hπr : π[r] = π₂[j₀.1 + (r - i₀)] := by
                rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
              rw [hπr, hπi, hor _ hrj, hor _ hj_lt]
              exact (show _ ≤ _ by omega).trans (le_max_right _ _)
          · rw [bccRecordLevel_of_isPrefix hL_pre (show i₀ < L.length by omega),
              ← bccRecordLevel_append_of_lt R (show i₀ < L.length by omega)]
            exact bccRecordLevel_mono π (by omega)
          · exact bccLastCoord_le_bccRecordLevel hi
        rw [hrec_eq]
        rcases le_total (bccRecordLevel π₁ i₀) (bccLastCoord d π[i]) with hle | hle
        · rw [max_eq_right hle, sub_self]; exact bot_le
        · rw [max_eq_left hle]
          have hstep : bccLastCoord d π₁[i₀] ≤ bccLastCoord d π[i] := by
            rw [hmatch, hπi, hor _ j₀.2, hor _ hj_lt]; omega
          have hsub_le : (bccRecordLevel π₁ i₀ - bccLastCoord d π[i]).toNat ≤
              (bccRecordLevel π₁ i₀ - bccLastCoord d π₁[i₀]).toNat := by omega
          exact (Nat.cast_le.mpr hsub_le).trans ((isBackbendPathFromTo_iff.mp h₁.1).2.2.2.2 i₀ hi₀)
      · obtain rfl : d = 0 := by omega
        obtain ⟨r, _, _, hr⟩ := exists_eq_bccRecordLevel hpath.1 i
        rw [hr, bccLastCoord_zero_dim, bccLastCoord_zero_dim, sub_self]; exact bot_le
  refine ⟨π, ⟨hback, hpath, hopen_chain⟩, hmem_sub, fun hlt i hi ↦ ?_⟩
  by_cases hiL : i < L.length
  · rw [List.getElem_append_left hiL, List.getElem_take]; exact hlt _ (List.getElem_mem _)
  · have hd : 0 < d := by
      by_contra h0; obtain rfl : d = 0 := by omega
      have := hlt y hy_mem₁; simp at this
    have hπi : π[i] = π₂[j₀.1 + (i - i₀)] := by
      rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
    have hlast₂ := h₂.1.2.2.2.1
    rw [List.getLast?_eq_some_getLast hne₂, Option.some.injEq, List.getLast_eq_getElem] at hlast₂
    have hor := h₂.1.bccLastCoord_eq_of_oriented hd
    rw [hπi, ← hlast₂, hor _ (by omega), hor _ (by omega)]; omega

/-- A strict-top open $\beta$-backbend path from $x$ to $y$ is an open $\beta$-backbend path whose
every non-final vertex lies strictly below height $y_d$. -/
def IsStrictTopOpenBackbendPath {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat : Set (BCCVertex d)) (x y : BCCVertex d) (π : List (BCCVertex d)) : Prop :=
  IsOpenBackbendPathFromTo ω β Vhat x y π ∧
    ∀ (i : ℕ) (hi : i < π.length - 1), bccLastCoord d π[i] < bccLastCoord d y
theorem isStrictTopOpenBackbendPath_def {d : ℕ} (ω : BCCBondConfig d) (β : BackbendSeq)
    (Vhat : Set (BCCVertex d)) (x y : BCCVertex d) (π : List (BCCVertex d)) :
    IsStrictTopOpenBackbendPath ω β Vhat x y π =
      (IsOpenBackbendPathFromTo ω β Vhat x y π ∧
        ∀ (i : ℕ) (hi : i < π.length - 1), bccLastCoord d π[i] < bccLastCoord d y) := (rfl)
@[simp, grind =] theorem isStrictTopOpenBackbendPath_iff {d : ℕ} {ω : BCCBondConfig d}
    {β : BackbendSeq} {Vhat : Set (BCCVertex d)} {x y : BCCVertex d} {π : List (BCCVertex d)} :
    IsStrictTopOpenBackbendPath ω β Vhat x y π ↔
      IsOpenBackbendPathFromTo ω β Vhat x y π ∧
        ∀ (i : ℕ) (hi : i < π.length - 1), bccLastCoord d π[i] < bccLastCoord d y := (Iff.rfl)

theorem IsStrictTopOpenBackbendPath.bccLastCoord_le {d : ℕ} {ω : BCCBondConfig d}
    {β : BackbendSeq} {Vhat : Set (BCCVertex d)} {x y : BCCVertex d} {π : List (BCCVertex d)}
    (h : IsStrictTopOpenBackbendPath ω β Vhat x y π) {u : BCCVertex d} (hu : u ∈ π) :
    bccLastCoord d u ≤ bccLastCoord d y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  by_cases hlt : i < π.length - 1
  · exact (h.2 i hlt).le
  · have hlast := h.1.1.2.2.2.1
    rw [List.getLast?_eq_some_getLast h.1.1.2.1.1, Option.some.injEq,
      List.getLast_eq_getElem] at hlast
    have hieq : i = π.length - 1 := by omega
    subst hieq; rw [hlast]

/-- **Strict-top concatenation**: concatenating strict-top open $\beta$-backbend paths $\pi_1$
($x \to y$ in $V_1$) and $\pi_2$ ($y \to z$ in $V_2$, staying at height $\ge y_d$ with $y_d < z_d$)
yields a strict-top open $\beta$-backbend path $\pi_1 \mathbin{+\!+} \pi_2.\mathrm{tail}$ from
$x$ to $z$ in $V_1 \cup V_2$. -/
theorem IsStrictTopOpenBackbendPath.append_tail {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {V₁ V₂ : Set (BCCVertex d)} {x y z : BCCVertex d} {π₁ π₂ : List (BCCVertex d)}
    (h₁ : IsStrictTopOpenBackbendPath ω β V₁ x y π₁)
    (h₂ : IsStrictTopOpenBackbendPath ω β V₂ y z π₂)
    (h₂_ge : ∀ u ∈ π₂, bccLastCoord d y ≤ bccLastCoord d u)
    (hyz : bccLastCoord d y < bccLastCoord d z) :
    IsStrictTopOpenBackbendPath ω β (V₁ ∪ V₂) x z (π₁ ++ π₂.tail) := by
  have hne₁ : π₁ ≠ [] := h₁.1.1.2.1.1
  rcases hπ₂ : π₂ with _ | ⟨a, ts⟩
  · exact False.elim (h₂.1.1.2.1.1 hπ₂)
  · have ha : a = y := by simpa [hπ₂] using h₂.1.1.2.2.1
    subst a
    have hts_ne : ts ≠ [] := by
      intro hnil; subst hnil
      have : y = z := by simpa [hπ₂] using h₂.1.1.2.2.2.1
      subst this; exact lt_irrefl _ hyz
    have hπ₁_last : π₁.getLast hne₁ = y := by
      have hlast := h₁.1.1.2.2.2.1
      rwa [List.getLast?_eq_some_getLast hne₁, Option.some.injEq] at hlast
    have hnd₂ : (y :: ts).Nodup := hπ₂ ▸ h₂.1.1.2.1.2.1
    have hchain₂ : (y :: ts).IsChain ((bccGraph d).bondOpenGraph ω).Adj := hπ₂ ▸ h₂.1.2.2
    have hopen_chain : (π₁ ++ ts).IsChain ((bccGraph d).bondOpenGraph ω).Adj := by
      refine List.isChain_append.mpr ⟨h₁.1.2.2, (List.isChain_cons.mp hchain₂).2,
        fun u hu v hv ↦ ?_⟩
      simp only [List.getLast?_eq_some_getLast hne₁, Option.mem_def, Option.some.injEq] at hu
      subst hu; rw [hπ₁_last]
      cases ts with
      | nil => contradiction
      | cons b bs =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv; subst hv
        exact (List.isChain_cons_cons.mp hchain₂).1
    have hdisj : ∀ u ∈ π₁, u ∉ ts := fun u hu₁ huts ↦ by
      have huy : u ≠ y := fun h ↦ (List.nodup_cons.mp hnd₂).1 (h ▸ huts)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu₁
      have hilt : i < π₁.length - 1 := by
        by_contra hge
        have hieq : i = π₁.length - 1 := by omega
        subst hieq; exact huy (by rw [← List.getLast_eq_getElem hne₁, hπ₁_last])
      have h1 := h₁.2 i hilt; have h2 := h₂_ge _ (hπ₂ ▸ List.mem_cons_of_mem y huts); omega
    have hpath : IsBCCPath (V₁ ∪ V₂) (π₁ ++ ts) :=
      ⟨List.append_ne_nil_of_left_ne_nil hne₁ ts,
        List.nodup_append.mpr ⟨h₁.1.1.2.1.2.1, (List.nodup_cons.mp hnd₂).2,
          fun u hu v hv huv ↦ hdisj u hu (huv ▸ hv)⟩,
        fun u hu ↦ (List.mem_append.mp hu).elim (fun h ↦ Or.inl (h₁.1.1.2.1.2.2.1 u h))
          (fun h ↦ Or.inr (h₂.1.1.2.1.2.2.1 u (hπ₂ ▸ List.mem_cons_of_mem y h))),
        hopen_chain.imp fun _ _ h ↦ ((bondOpenGraph_adj _ _ _ _).mp h).1⟩
    have hhead : (π₁ ++ ts).head? = some x := by
      rw [List.head?_append_of_ne_nil π₁ hne₁, h₁.1.1.2.2.1]
    have hlast : (π₁ ++ ts).getLast? = some z := by
      rw [List.getLast?_append_of_ne_nil π₁ hts_ne]
      have h2 := h₂.1.1.2.2.2.1; rw [hπ₂, List.getLast?_cons_of_ne_nil hts_ne] at h2; exact h2
    have hback : IsBackbendPathFromTo β (V₁ ∪ V₂) x z (π₁ ++ ts) := by
      refine isBackbendPathFromTo_iff.mpr ⟨h₁.1.1.1, hpath, hhead, hlast, fun i hi ↦ ?_⟩
      by_cases hi₁ : i < π₁.length
      · rw [bccRecordLevel_append_of_lt ts hi₁, List.getElem_append_left hi₁]
        exact (isBackbendPathFromTo_iff.mp h₁.1.1).2.2.2.2 i hi₁
      · let t : ℕ := i - π₁.length
        have ht : t < ts.length := by rw [List.length_append] at hi; omega
        have hrec : bccRecordLevel (π₁ ++ ts) i = bccRecordLevel (y :: ts) (t + 1) := by
          refine le_antisymm ((bccRecordLevel_le_iff hpath.1).mpr fun r hr hri ↦ ?_)
            ((bccRecordLevel_le_iff (List.cons_ne_nil y ts)).mpr fun s hs hst ↦ ?_)
          · by_cases hr₁ : r < π₁.length
            · rw [List.getElem_append_left hr₁]
              exact (h₁.bccLastCoord_le (List.getElem_mem _)).trans
                ((le_bccRecordLevel_iff (List.cons_ne_nil y ts)).mpr
                  ⟨0, by simp, Nat.zero_le _, le_rfl⟩)
            · rw [List.getElem_append_right (by omega)]
              exact (le_bccRecordLevel_iff (List.cons_ne_nil y ts)).mpr
                ⟨r - π₁.length + 1, by simp; omega, by omega, by simp⟩
          · cases s with
            | zero =>
              refine (le_bccRecordLevel_iff hpath.1).mpr
                ⟨π₁.length - 1, by rw [List.length_append]; omega, by omega, ?_⟩
              have hlt1 : π₁.length - 1 < π₁.length :=
                Nat.sub_lt (List.length_pos_iff.mpr hne₁) Nat.one_pos
              rw [List.getElem_append_left hlt1, ← List.getLast_eq_getElem hne₁, hπ₁_last]; rfl
            | succ s =>
              refine (le_bccRecordLevel_iff hpath.1).mpr
                ⟨π₁.length + s, by rw [List.length_append]; simp at hs; omega, by omega, ?_⟩
              rw [List.getElem_append_right (by omega)]; simp
        have hget : (π₁ ++ ts)[i] = (y :: ts)[t + 1]'(by simp [ht]) := by
          rw [List.getElem_append_right (by omega)]; rfl
        rw [hrec, hget]
        exact (isBackbendPathFromTo_iff.mp (hπ₂ ▸ h₂.1.1)).2.2.2.2 (t + 1) (by simp [ht])
    refine ⟨⟨hback, hpath, hopen_chain⟩, fun i hi ↦ ?_⟩
    by_cases hi₁ : i < π₁.length
    · rw [List.getElem_append_left hi₁]
      exact (h₁.bccLastCoord_le (List.getElem_mem _)).trans_lt hyz
    · rw [List.getElem_append_right (by omega)]
      have ht : i - π₁.length + 1 < (y :: ts).length - 1 := by
        rw [List.length_append, List.tail_cons] at hi; simp; omega
      simpa using (hπ₂ ▸ h₂.2) (i - π₁.length + 1) ht

end PathSurgery

end Papers.arxiv_2108_10025
