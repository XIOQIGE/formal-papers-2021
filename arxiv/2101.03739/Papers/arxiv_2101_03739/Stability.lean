module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Danyang Liu, Rong Hu, and Yaping Fang,
"Solvability of a Regular Polynomial Vector Optimization Problem without Convexity",
arXiv:2101.03739 (v1), https://arxiv.org/abs/2101.03739.
Original paper copyright (c) 2021 Danyang Liu, Rong Hu, and Yaping Fang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Semicontinuity.SetValued.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2101_03739.Existence
public import Papers.arxiv_2101_03739.LocalRegularity

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stability Analysis for Regular Non-Convex PVOP

This module formalizes all results of Section 6 ("Stability Analysis") of Danyang Liu, Rong Hu,
and Yaping Fang, *Solvability of a Regular Polynomial Vector Optimization Problem without Convexity*
(`arXiv:2101.03739v1`, compiled source `polynomial-arxiv.tex`):

- **Small-perturbation stability of emptiness, existence, and compactness (§6, Theorem 6.1)**:
  - `eventually_weakParetoSolSet_add_eq_empty`: if `SOL^w(K_∞, f^∞) = ∅`, then for all sufficiently
    small perturbations `g ∈ VecPolySpace n d`, `SOL^w(K, f + g) = ∅`.
  - `eventually_nonempty_and_isCompact_add`: if `SOL^w(K_∞, f^∞) = {0}`, then for all sufficiently
    small perturbations `g ∈ VecPolySpace n d`, `SOL^s(K, f + g)` is nonempty and
    `SOL^w(K, f + g)` is compact.
- **Closed-graph upper semicontinuity criterion (§6, Lemma 6.1)**:
  - `upperHemicontinuousAt_of_locallyBounded_closedGraph`: specialization of Rockafellar–Wets
    Theorems 5.7 and 5.19 (`SetValued.upperHemicontinuousWithinAt_of_isClosed_graphOn`) to
    set-valued mappings into Euclidean spaces.
- **Weak Pareto solution mapping stability (§6, Theorem 6.2)**:
  - `weakParetoSolMap`: the set-valued mapping `f ↦ SOL^w(K, toVecPoly f)` on `VecPolySpace n d`.
  - `isClosed_graphOn_weakParetoSolMap`: when `K` is closed, `weakParetoSolMap K d` has closed
    graph over `Set.univ` in `VecPolySpace n d × EuclideanSpace ℝ (Fin n)`.
  - `isLocallyBoundedWithinAt_weakParetoSolMap` and `isLocallyBoundedOn_weakParetoSolMap`: when `K`
    is nonempty, closed, and convex and `f ∈ stronglyRegularFamily K d`, `weakParetoSolMap K d` is
    locally bounded at `f`, with explicit open-ball witness
    `exists_ball_isBounded_weakParetoSolMap_add`.
  - `upperHemicontinuousAt_weakParetoSolMap` and `upperHemicontinuousOn_weakParetoSolMap`: when
    `K` is nonempty, closed, and convex, `weakParetoSolMap K d` is upper hemicontinuous at every
    `f ∈ stronglyRegularFamily K d` and on `stronglyRegularFamily K d`.
- **Non-vacuity witnesses**: `exists_nontrivial_stability_witness`.

## Main declarations

- `Papers.«arxiv-2101.03739».eventually_weakParetoSolSet_add_eq_empty`,
  `Papers.«arxiv-2101.03739».eventually_nonempty_and_isCompact_add`.
- `Papers.«arxiv-2101.03739».upperHemicontinuousAt_of_locallyBounded_closedGraph`.
- `Papers.«arxiv-2101.03739».weakParetoSolMap`,
  `Papers.«arxiv-2101.03739».weakParetoSolMap_def`,
  `Papers.«arxiv-2101.03739».mem_weakParetoSolMap_iff`,
  `Papers.«arxiv-2101.03739».isClosed_graphOn_weakParetoSolMap`,
  `Papers.«arxiv-2101.03739».exists_ball_isBounded_weakParetoSolMap_add`,
  `Papers.«arxiv-2101.03739».isLocallyBoundedWithinAt_weakParetoSolMap`,
  `Papers.«arxiv-2101.03739».isLocallyBoundedOn_weakParetoSolMap`,
  `Papers.«arxiv-2101.03739».upperHemicontinuousAt_weakParetoSolMap`,
  `Papers.«arxiv-2101.03739».upperHemicontinuousOn_weakParetoSolMap`,
  `Papers.«arxiv-2101.03739».exists_nontrivial_stability_witness`.

## Source correspondence

Anchored to `polynomial-arxiv.tex` (`arXiv:2101.03739v1`, Section 6):

- §6 Theorem 6.1 (`\label{localper}`):
  `eventually_weakParetoSolSet_add_eq_empty`,
  `eventually_nonempty_and_isCompact_add`.
- §6 Lemma 6.1 (`\label{lems6}`):
  `upperHemicontinuousAt_of_locallyBounded_closedGraph`.
- §6 Theorem 6.2 (`\label{uppercon}`):
  `weakParetoSolMap`, `isClosed_graphOn_weakParetoSolMap`,
  `exists_ball_isBounded_weakParetoSolMap_add`, `isLocallyBoundedWithinAt_weakParetoSolMap`,
  `isLocallyBoundedOn_weakParetoSolMap`, `upperHemicontinuousAt_weakParetoSolMap`,
  `upperHemicontinuousOn_weakParetoSolMap`.
-/

@[expose] public section

namespace Papers.arxiv_2101_03739

open Filter Topology
open scoped Pointwise

/-! ### Small-perturbation stability (§6, Theorem 6.1) -/

section SmallPerturbationStability

/-- Small-perturbation stability of emptiness of `SOL^w(K, f)`: when `s ≥ 1`, `K` is nonempty,
`1 ≤ d i` for all `i`, every component of `f : VecPolySpace n d` attains degree `d i`, and
`SOL^w(K_∞, f^∞) = ∅`, there exists `ε > 0` such that `SOL^w(K, f + g) = ∅` for all
`g : VecPolySpace n d` with `‖g‖ < ε`. -/
theorem eventually_weakParetoSolSet_add_eq_empty {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ} (hKne : K.Nonempty)
    (hdeg : ∀ i, 1 ≤ d i) {f : VecPolySpace n d}
    (hfdeg : ∀ i, (toVecPoly f i).totalDegree = d i)
    (hempty : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly f)) = ∅) :
    ∃ ε > 0, ∀ g : VecPolySpace n d, ‖g‖ < ε →
      weakParetoSolSet K (toVecPoly (f + g)) = ∅ := by
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ :=
    eventually_weakParetoSolSet_asymptoticCone_eq_empty hdeg hfdeg hempty
  have hf_reg : IsStronglyRegular K (toVecPoly f) := by
    rw [isStronglyRegular_iff, hempty]
    exact Bornology.isBounded_empty
  obtain ⟨ε₂, hε₂_pos, hε₂_ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_stronglyRegularFamily K d) f
      (mem_stronglyRegularFamily_iff.mpr ⟨hfdeg, hf_reg⟩)
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun g hg ↦ ?_⟩
  have hnorm1 : ‖(f + g) - f‖ < ε₁ := by
    simpa only [add_sub_cancel_left] using lt_of_lt_of_le hg (min_le_left _ _)
  have hnorm2 : ‖(f + g) - f‖ < ε₂ := by
    simpa only [add_sub_cancel_left] using lt_of_lt_of_le hg (min_le_right _ _)
  have hfg_mem : f + g ∈ stronglyRegularFamily K d :=
    hε₂_ball (by simpa only [Metric.mem_ball, dist_eq_norm] using hnorm2)
  have hfg_deg : ∀ i, 1 ≤ (toVecPoly (f + g) i).totalDegree := fun i ↦
    ((mem_stronglyRegularFamily_iff.mp hfg_mem).1 i).symm ▸ hdeg i
  exact weakParetoSolSet_eq_empty_of_asymptoticCone_eq_empty hKne hfg_deg (hε₁ (f + g) hnorm1)

/-- Small-perturbation stability of Pareto existence and weak-Pareto compactness: when `s ≥ 1`, `K`
is nonempty and closed, `1 ≤ d i` for all `i`, every component of `f : VecPolySpace n d` attains
degree `d i`, and `SOL^w(K_∞, f^∞) = {0}`, there exists `ε > 0` such that `SOL^s(K, f + g)` is
nonempty and `SOL^w(K, f + g)` is compact for all `g : VecPolySpace n d` with `‖g‖ < ε`. -/
theorem eventually_nonempty_and_isCompact_add {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hdeg : ∀ i, 1 ≤ d i) {f : VecPolySpace n d}
    (hfdeg : ∀ i, (toVecPoly f i).totalDegree = d i)
    (hweak : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly f)) = {0}) :
    ∃ ε > 0, ∀ g : VecPolySpace n d, ‖g‖ < ε →
      (paretoSolSet K (toVecPoly (f + g))).Nonempty ∧
        IsCompact (weakParetoSolSet K (toVecPoly (f + g))) := by
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ :=
    eventually_weakParetoSolSet_asymptoticCone_eq_singleton_zero hdeg hfdeg hweak
  have hf_reg : IsStronglyRegular K (toVecPoly f) := by
    rw [isStronglyRegular_iff, hweak]
    exact Bornology.isBounded_singleton
  obtain ⟨ε₂, hε₂_pos, hε₂_ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_stronglyRegularFamily K d) f
      (mem_stronglyRegularFamily_iff.mpr ⟨hfdeg, hf_reg⟩)
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun g hg ↦ ?_⟩
  have hnorm1 : ‖(f + g) - f‖ < ε₁ := by
    simpa only [add_sub_cancel_left] using lt_of_lt_of_le hg (min_le_left _ _)
  have hnorm2 : ‖(f + g) - f‖ < ε₂ := by
    simpa only [add_sub_cancel_left] using lt_of_lt_of_le hg (min_le_right _ _)
  have hfg_mem : f + g ∈ stronglyRegularFamily K d :=
    hε₂_ball (by simpa only [Metric.mem_ball, dist_eq_norm] using hnorm2)
  have hfg_deg : ∀ i, 1 ≤ (toVecPoly (f + g) i).totalDegree := fun i ↦
    ((mem_stronglyRegularFamily_iff.mp hfg_mem).1 i).symm ▸ hdeg i
  exact nonempty_paretoSolSet_and_isCompact_weakParetoSolSet hKne hKcl hfg_deg (hε₁ (f + g) hnorm1)

end SmallPerturbationStability

/-! ### Closed-graph upper semicontinuity and solution-map stability (§6, Lemma 6.1, Theorem 6.2) -/

section SolutionMapStability

/-- A set-valued map `T : X → Set Y` is locally bounded at `x` within `s` if there exists an open
neighborhood `U` of `x` such that `⋃ y ∈ U ∩ s, T y` is bounded. -/
def IsLocallyBoundedWithinAt {X Y : Type*} [TopologicalSpace X] [Bornology Y]
    (T : X → Set Y) (s : Set X) (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Bornology.IsBounded (⋃ y ∈ U ∩ s, T y)

/-- A set-valued map `T : X → Set Y` is locally bounded on `A` within `s` if it is locally bounded
within `s` at every point of `A`. -/
def IsLocallyBoundedOn {X Y : Type*} [TopologicalSpace X] [Bornology Y]
    (T : X → Set Y) (s A : Set X) : Prop :=
  ∀ x ∈ A, IsLocallyBoundedWithinAt T s x

private lemma upperHemicontinuousWithinAt_of_isClosed_graphOn {X Y : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup Y] [ProperSpace Y]
    {T : X → Set Y} {s : Set X} {x : X}
    (hg : IsClosed {p : X × Y | p.2 ∈ T p.1})
    (hb : IsLocallyBoundedWithinAt T Set.univ x) :
    UpperHemicontinuousWithinAt T s x := by
  intro u hu
  have hTx_int : T x ⊆ interior u := fun z hz ↦
    mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hu z hz)
  refine (Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).mono fun x' hx' ↦
    Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.mpr hx') interior_subset
  by_contra hnot
  obtain ⟨V, hVopen, hxV, hVbdd⟩ := hb
  have hex : ∀ k : ℕ, ∃ y ∈ V ∩ Metric.ball x (1 / ((k : ℝ) + 1)), ¬ T y ⊆ interior u := by
    intro k
    have hnhds : V ∩ Metric.ball x (1 / ((k : ℝ) + 1)) ∈ 𝓝 x :=
      Filter.inter_mem (hVopen.mem_nhds hxV) (Metric.ball_mem_nhds x (by positivity))
    by_contra h
    push Not at h
    exact hnot (Filter.eventually_of_mem hnhds h)
  choose y hy_mem hy_not using hex
  have hy_tend : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    rw [eventually_atTop]
    refine ⟨K, fun k hk ↦ ?_⟩
    have hball : dist (y k) x < 1 / ((k : ℝ) + 1) := (hy_mem k).2
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact hball.trans_le (hle.trans hK.le)
  have hz_ex : ∀ k : ℕ, ∃ z ∈ T (y k), z ∉ interior u := fun k ↦ Set.not_subset.mp (hy_not k)
  choose z hz_mem hz_not using hz_ex
  have hz_cl : ∀ k : ℕ, z k ∈ closure (⋃ y ∈ V ∩ Set.univ, T y) := fun k ↦
    subset_closure (Set.mem_iUnion₂.mpr ⟨y k, ⟨(hy_mem k).1, Set.mem_univ _⟩, hz_mem k⟩)
  have hcomp : IsCompact (closure (⋃ y ∈ V ∩ Set.univ, T y)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hVbdd.closure
  obtain ⟨zStar, _, φ, hφ_mono, hφ_tend⟩ := hcomp.isSeqCompact hz_cl
  have hyz_tend : Tendsto (fun k ↦ (y (φ k), z (φ k))) atTop (𝓝 (x, zStar)) :=
    (hy_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_tend
  have hyz_mem : ∀ k : ℕ, (y (φ k), z (φ k)) ∈ {p : X × Y | p.2 ∈ T p.1} := fun k ↦
    hz_mem (φ k)
  have hlim_mem : (x, zStar) ∈ {p : X × Y | p.2 ∈ T p.1} :=
    hg.mem_of_tendsto hyz_tend (Eventually.of_forall hyz_mem)
  have hzStar_u : zStar ∈ interior u := hTx_int hlim_mem
  have hev_u : ∀ᶠ k in atTop, z (φ k) ∈ interior u :=
    hφ_tend.eventually (isOpen_interior.mem_nhds hzStar_u)
  obtain ⟨k, hk⟩ := hev_u.exists
  exact hz_not (φ k) hk

/-- Euclidean specialization of the closed-graph upper semicontinuity criterion (Rockafellar–Wets
Theorems 5.7 and 5.19): if `T : EuclideanSpace ℝ (Fin κ) → Set (EuclideanSpace ℝ (Fin n))` is
locally bounded at `x` within `Set.univ` and has closed graph over `Set.univ`, then `T` is upper
hemicontinuous at `x`. -/
theorem upperHemicontinuousAt_of_locallyBounded_closedGraph {κ n : ℕ}
    {T : EuclideanSpace ℝ (Fin κ) → Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin κ)}
    (hb : IsLocallyBoundedWithinAt T Set.univ x)
    (hg : IsClosed {p : EuclideanSpace ℝ (Fin κ) × EuclideanSpace ℝ (Fin n) | p.2 ∈ T p.1}) :
    UpperHemicontinuousAt T x :=
  upperHemicontinuousWithinAt_univ_iff.mp
    (upperHemicontinuousWithinAt_of_isClosed_graphOn hg hb)

/-- The weak Pareto efficient solution mapping `f ↦ SOL^w(K, f)` on the bounded-degree vector
polynomial space `VecPolySpace n d`. -/
noncomputable def weakParetoSolMap {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin s → ℕ) : VecPolySpace n d → Set (EuclideanSpace ℝ (Fin n)) :=
  fun f ↦ weakParetoSolSet K (toVecPoly f)

/-- Definitional equality for `Papers.«arxiv-2101.03739».weakParetoSolMap`. -/
theorem weakParetoSolMap_def {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (d : Fin s → ℕ) :
    weakParetoSolMap K d = fun f ↦ weakParetoSolSet K (toVecPoly f) := rfl

/-- Membership characterization for `weakParetoSolMap`. -/
@[simp, grind =]
theorem mem_weakParetoSolMap_iff {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ}
    {f : VecPolySpace n d} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ weakParetoSolMap K d f ↔ x ∈ weakParetoSolSet K (toVecPoly f) := Iff.rfl

private lemma exists_frequently_atTop_fin_stability {s : ℕ} {P : ℕ → Fin s → Prop}
    (h : ∀ k, ∃ i : Fin s, P k i) :
    ∃ i₀ : Fin s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) i₀ := by
  have hfreq : ∃ i₀ : Fin s, ∃ᶠ k in atTop, P k i₀ := by
    by_contra hnot
    push Not at hnot
    simp only [Filter.eventually_atTop] at hnot
    choose N hN using hnot
    let M : ℕ := Finset.univ.sup N
    obtain ⟨i, hi⟩ := h M
    exact hN i M (Finset.le_sup (Finset.mem_univ i)) hi
  obtain ⟨i₀, hi₀⟩ := hfreq
  exact ⟨i₀, Filter.extraction_of_frequently_atTop hi₀⟩

/-- Closedness of the graph of `SOL^w(K, ·)` over `Set.univ` in
`VecPolySpace n d × EuclideanSpace ℝ (Fin n)` whenever `K` is closed. -/
theorem isClosed_graphOn_weakParetoSolMap {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKcl : IsClosed K) (d : Fin s → ℕ) :
    IsClosed {p : VecPolySpace n d × EuclideanSpace ℝ (Fin n) |
      p.2 ∈ weakParetoSolMap K d p.1} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p hmem hlim
  have hf : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hy : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  rw [Set.mem_ofPred_eq, mem_weakParetoSolMap_iff, mem_weakParetoSolSet_iff]
  refine ⟨hKcl.mem_of_tendsto hy (Eventually.of_forall fun k ↦ (hmem k).1), fun z hz ↦ ?_⟩
  have hcoord : ∀ k : ℕ, ∃ i : Fin s,
      evalVecPoly (toVecPoly (seq k).1) (seq k).2 i ≤ evalVecPoly (toVecPoly (seq k).1) z i :=
    fun k ↦ (mem_weakParetoSolSet_iff.mp (hmem k)).2 z hz
  obtain ⟨i₀, φ, hφ_mono, hφ_le⟩ := exists_frequently_atTop_fin_stability hcoord
  have hf_sub : Tendsto (fun k ↦ (seq (φ k)).1) atTop (𝓝 p.1) :=
    hf.comp hφ_mono.tendsto_atTop
  have hy_sub : Tendsto (fun k ↦ (seq (φ k)).2) atTop (𝓝 p.2) :=
    hy.comp hφ_mono.tendsto_atTop
  have hlim_lhs :
      Tendsto (fun k ↦ evalVecPoly (toVecPoly (seq (φ k)).1) (seq (φ k)).2 i₀)
        atTop (𝓝 (evalVecPoly (toVecPoly p.1) p.2 i₀)) :=
    ((continuous_apply i₀).continuousAt.tendsto).comp (tendsto_evalVecPoly_toVecPoly hf_sub hy_sub)
  have hlim_rhs :
      Tendsto (fun k ↦ evalVecPoly (toVecPoly (seq (φ k)).1) z i₀)
        atTop (𝓝 (evalVecPoly (toVecPoly p.1) z i₀)) :=
    ((continuous_apply i₀).continuousAt.tendsto).comp
      (tendsto_evalVecPoly_toVecPoly hf_sub tendsto_const_nhds)
  exact ⟨i₀, le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hφ_le⟩

/-- Explicit open-ball local boundedness of `SOL^w(K, ·)` at a strongly regular polynomial
`f ∈ GR^d_s` when `K` is nonempty, closed, and convex: there exists `δ > 0` such that
`⋃ h ∈ Metric.ball 0 δ, SOL^w(K, f + h)` is bounded. -/
theorem exists_ball_isBounded_weakParetoSolMap_add {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    {f : VecPolySpace n d} (hf : f ∈ stronglyRegularFamily K d) :
    ∃ δ > 0, Bornology.IsBounded
      (⋃ h ∈ Metric.ball (0 : VecPolySpace n d) δ, weakParetoSolMap K d (f + h)) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_stronglyRegularFamily K d) f hf
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hclosed_sub : ∀ h ∈ Metric.closedBall (0 : VecPolySpace n d) δ,
      f + h ∈ stronglyRegularFamily K d := fun h hh ↦ by
    refine hδ₀_ball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    exact hh.trans_lt (half_lt_self hδ₀_pos)
  refine ⟨δ, hδ_pos, ?_⟩
  by_contra hnb
  have hex : ∀ k : ℕ, ∃ h ∈ Metric.ball (0 : VecPolySpace n d) δ,
      ∃ x ∈ weakParetoSolMap K d (f + h), (k : ℝ) + 1 ≤ ‖x‖ := by
    intro k
    by_contra hnot
    push Not at hnot
    refine hnb (isBounded_iff_forall_norm_le.mpr ⟨(k : ℝ) + 1, fun x hx ↦ ?_⟩)
    obtain ⟨h, hh, hxh⟩ := Set.mem_iUnion₂.mp hx
    exact (hnot h hh x hxh).le
  choose hSeq hh_ball xSeq hx_sol hx_norm using hex
  have hx_pos : ∀ k, 0 < ‖xSeq k‖ := fun k ↦ lt_of_lt_of_le (by positivity) (hx_norm k)
  have hx_top : Tendsto (fun k ↦ ‖xSeq k‖) atTop atTop :=
    tendsto_atTop_mono hx_norm (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let uSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖xSeq k‖⁻¹ • xSeq k
  have hu_sphere : ∀ k, uSeq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp [uSeq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hx_pos k)),
      inv_mul_cancel₀ (hx_pos k).ne']
  obtain ⟨xStar, hxStar_sphere, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).isSeqCompact hu_sphere
  have hxStar_norm : ‖xStar‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hxStar_sphere
  have hxStar_ne : xStar ≠ 0 := fun h0 ↦ by simp [h0] at hxStar_norm
  have hh_cl : ∀ m, hSeq (φ m) ∈ Metric.closedBall (0 : VecPolySpace n d) δ := fun m ↦
    Metric.ball_subset_closedBall (hh_ball (φ m))
  obtain ⟨h, hh_mem, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_closedBall (0 : VecPolySpace n d) δ).isSeqCompact hh_cl
  let η : ℕ → ℕ := φ ∘ ψ
  have hη_mono : StrictMono η := hφ_mono.comp hψ_mono
  have ht_top : Tendsto (fun r ↦ ‖xSeq (η r)‖) atTop atTop :=
    hx_top.comp hη_mono.tendsto_atTop
  have hu_tend : Tendsto (fun r ↦ ‖xSeq (η r)‖⁻¹ • xSeq (η r)) atTop (𝓝 xStar) :=
    hφ_tend.comp hψ_mono.tendsto_atTop
  have hfh_tend : Tendsto (fun r ↦ f + hSeq (η r)) atTop (𝓝 (f + h)) :=
    tendsto_const_nhds.add hψ_tend
  have hfh_mem : f + h ∈ stronglyRegularFamily K d := hclosed_sub h hh_mem
  obtain ⟨hfh_deg, hfh_reg⟩ := mem_stronglyRegularFamily_iff.mp hfh_mem
  have hxStar_cone : xStar ∈ asymptoticCone ℝ K :=
    mem_asymptoticCone_iff_seq.mpr
      ⟨fun r ↦ ‖xSeq (η r)‖, fun r ↦ xSeq (η r), fun r ↦ hx_pos (η r), ht_top,
        fun r ↦ (hx_sol (η r)).1, hu_tend⟩
  obtain ⟨x₀, hx₀K⟩ := hKne
  have hxStar_weak :
      xStar ∈ weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly (toVecPoly (f + h))) := by
    rw [mem_weakParetoSolSet_iff]
    refine ⟨hxStar_cone, fun v hv ↦ ?_⟩
    have hpt_mem : ∀ r : ℕ, x₀ + ‖xSeq (η r)‖ • v ∈ K := fun r ↦ by
      have hv_smul : ‖xSeq (η r)‖ • v ∈ asymptoticCone ℝ K :=
        smul_mem_asymptoticCone (hx_pos (η r)).le hv
      have hmem_sum : x₀ + ‖xSeq (η r)‖ • v ∈ K + asymptoticCone ℝ K :=
        Set.add_mem_add hx₀K hv_smul
      rwa [add_asymptoticCone_eq_self_of_convex ⟨x₀, hx₀K⟩ hKcl hKconv] at hmem_sum
    have hcoord : ∀ r : ℕ, ∃ i : Fin s,
        evalVecPoly (toVecPoly (f + hSeq (η r))) (xSeq (η r)) i ≤
          evalVecPoly (toVecPoly (f + hSeq (η r))) (x₀ + ‖xSeq (η r)‖ • v) i :=
      fun r ↦ (mem_weakParetoSolSet_iff.mp (hx_sol (η r))).2 (x₀ + ‖xSeq (η r)‖ • v) (hpt_mem r)
    obtain ⟨i₀, θ, hθ_mono, hθ_le⟩ := exists_frequently_atTop_fin_stability hcoord
    have ht_sub : Tendsto (fun j ↦ ‖xSeq (η (θ j))‖) atTop atTop :=
      ht_top.comp hθ_mono.tendsto_atTop
    have hu_sub : Tendsto (fun j ↦ ‖xSeq (η (θ j))‖⁻¹ • xSeq (η (θ j))) atTop (𝓝 xStar) :=
      hu_tend.comp hθ_mono.tendsto_atTop
    have hfh_sub : Tendsto (fun j ↦ f + hSeq (η (θ j))) atTop (𝓝 (f + h)) :=
      hfh_tend.comp hθ_mono.tendsto_atTop
    have hv_sub : Tendsto (fun j ↦ ‖xSeq (η (θ j))‖⁻¹ • (x₀ + ‖xSeq (η (θ j))‖ • v))
        atTop (𝓝 v) := by
      have h0 : Tendsto (fun j ↦ ‖xSeq (η (θ j))‖⁻¹ • x₀) atTop
          (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
        simpa only [Function.comp_def, zero_smul] using
          (tendsto_inv_atTop_zero.comp ht_sub).smul_const x₀
      have hsum : Tendsto (fun j ↦ ‖xSeq (η (θ j))‖⁻¹ • x₀ + v) atTop (𝓝 (0 + v)) :=
        h0.add tendsto_const_nhds
      rw [zero_add] at hsum
      refine hsum.congr fun j ↦ ?_
      rw [smul_add, inv_smul_smul₀ (hx_pos (η (θ j))).ne']
    have hlim_lhs :=
      tendsto_evalVecPoly_toVecPoly_div_pow_of_tendsto hfh_sub hfh_deg ht_sub hu_sub i₀
    have hlim_rhs :=
      tendsto_evalVecPoly_toVecPoly_div_pow_of_tendsto hfh_sub hfh_deg ht_sub hv_sub i₀
    refine ⟨i₀, le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun j ↦ ?_⟩
    exact div_le_div_of_nonneg_right (hθ_le j) (pow_nonneg (hx_pos (η (θ j))).le _)
  have hxStar_zero : xStar = 0 :=
    Set.mem_singleton_iff.mp ((isStronglyRegular_iff_subset_singleton_zero.mp hfh_reg) hxStar_weak)
  exact hxStar_ne hxStar_zero

/-- Local boundedness of the weak Pareto solution mapping `SOL^w(K, ·)` at every strongly regular
vector polynomial `f ∈ GR^d_s` within `Set.univ` when `K` is nonempty, closed, and convex. -/
theorem isLocallyBoundedWithinAt_weakParetoSolMap {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    {f : VecPolySpace n d} (hf : f ∈ stronglyRegularFamily K d) :
    IsLocallyBoundedWithinAt (weakParetoSolMap K d) Set.univ f := by
  obtain ⟨δ, hδ_pos, hbdd⟩ :=
    exists_ball_isBounded_weakParetoSolMap_add hKne hKcl hKconv hf
  refine ⟨Metric.ball f δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, hbdd.subset ?_⟩
  intro x hx
  obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨g - f,
    by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hg.1,
    by simpa only [add_sub_cancel] using hxg⟩

/-- Local boundedness of `SOL^w(K, ·)` on the strongly regular family `GR^d_s` within `Set.univ`
when `K` is nonempty, closed, and convex. -/
theorem isLocallyBoundedOn_weakParetoSolMap {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) :
    IsLocallyBoundedOn (weakParetoSolMap K d) Set.univ (stronglyRegularFamily K d) :=
  fun _ hf ↦ isLocallyBoundedWithinAt_weakParetoSolMap hKne hKcl hKconv hf

/-- Pointwise upper hemicontinuity of the weak Pareto solution mapping `SOL^w(K, ·)` at every
strongly regular `f ∈ GR^d_s` when `K` is nonempty, closed, and convex. -/
theorem upperHemicontinuousAt_weakParetoSolMap {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    {f : VecPolySpace n d} (hf : f ∈ stronglyRegularFamily K d) :
    UpperHemicontinuousAt (weakParetoSolMap K d) f :=
  upperHemicontinuousWithinAt_univ_iff.mp
    (upperHemicontinuousWithinAt_of_isClosed_graphOn
      (isClosed_graphOn_weakParetoSolMap hKcl d)
      (isLocallyBoundedWithinAt_weakParetoSolMap hKne hKcl hKconv hf))

/-- Upper hemicontinuity of the weak Pareto solution mapping `SOL^w(K, ·)` on the strongly regular
family `GR^d_s` when `K` is nonempty, closed, and convex. -/
theorem upperHemicontinuousOn_weakParetoSolMap {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {d : Fin s → ℕ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) :
    UpperHemicontinuousOn (weakParetoSolMap K d) (stronglyRegularFamily K d) :=
  fun _ hf ↦ upperHemicontinuousWithinAt_of_isClosed_graphOn
    (isClosed_graphOn_weakParetoSolMap hKcl d)
    (isLocallyBoundedWithinAt_weakParetoSolMap hKne hKcl hKconv hf)

end SolutionMapStability

/-! ### Non-vacuity witness for Section 6 -/

section NonVacuityWitness

/-- Unconditional non-degenerate `n = 2, s = 2` witness instantiating Theorems 6.1 and 6.2:
on the nonempty closed convex cone `K = {(x₁, x₂) : 0 ≤ x₁ ≤ x₂}` with degree vector `d = (2, 2)`,
there exists `f ∈ stronglyRegularFamily K d` with `SOL^w(K_∞, f^∞) = {0}` at which small
perturbations preserve Pareto nonemptiness and weak-Pareto compactness, `weakParetoSolMap K d` is
locally bounded and upper hemicontinuous at `f`, and `weakParetoSolMap K d` is upper
hemicontinuous on `stronglyRegularFamily K d`. -/
theorem exists_nontrivial_stability_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ x 1}
    let d : Fin 2 → ℕ := ![2, 2]
    K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧
      ∃ f : VecPolySpace 2 d,
        f ∈ stronglyRegularFamily K d ∧
        (∃ ε > 0, ∀ g : VecPolySpace 2 d, ‖g‖ < ε →
          (paretoSolSet K (toVecPoly (f + g))).Nonempty ∧
            IsCompact (weakParetoSolSet K (toVecPoly (f + g)))) ∧
        IsLocallyBoundedWithinAt (weakParetoSolMap K d) Set.univ f ∧
        UpperHemicontinuousAt (weakParetoSolMap K d) f ∧
        UpperHemicontinuousOn (weakParetoSolMap K d) (stronglyRegularFamily K d) := by
  intro K d
  have hKne : K.Nonempty := ⟨0, le_rfl, le_rfl⟩
  have hKcl : IsClosed K := by
    have heq : K = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ x 1} := rfl
    rw [heq]
    exact (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous
        (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hKconv : Convex ℝ K := fun x hx y hy a b ha hb _ ↦ by
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hx.2, hy.2]
  obtain ⟨⟨f, hf_sreg, _, hf_sol, _⟩, _⟩ := exists_nontrivial_localRegularity_witness
  have hd1 : ∀ i : Fin 2, 1 ≤ d i := fun i ↦ by fin_cases i <;> decide
  have hfdeg : ∀ i : Fin 2, (toVecPoly f i).totalDegree = d i :=
    (mem_stronglyRegularFamily_iff.mp hf_sreg).1
  exact ⟨hKne, hKcl, hKconv, f, hf_sreg,
    eventually_nonempty_and_isCompact_add hKne hKcl hd1 hfdeg hf_sol,
    isLocallyBoundedWithinAt_weakParetoSolMap hKne hKcl hKconv hf_sreg,
    upperHemicontinuousAt_weakParetoSolMap hKne hKcl hKconv hf_sreg,
    upperHemicontinuousOn_weakParetoSolMap hKne hKcl hKconv⟩

end NonVacuityWitness

end Papers.arxiv_2101_03739
