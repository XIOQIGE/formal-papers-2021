module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Funcke, Tobias Hartung, Karl Jansen,
   Stefan Kühn, Manuel Schneider, Paolo Stornati, "Best-approximation error for parametric
   quantum circuits", arXiv:2107.07378, https://arxiv.org/abs/2107.07378, DOI:
   https://doi.org/10.1109/ICWS53863.2021.00096. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2107_07378.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Compactness.Compact

/-!
# Best-Approximation Error and Voronoi Estimation

Formalization of Section 4 (and Eq. (32) of Section 8) of Lena Funcke, Tobias Hartung,
Karl Jansen, Stefan Kühn, Manuel Schneider, and Paolo Stornati, *"Best-approximation error for
parametric quantum circuits"* (`arXiv:2107.07378`), from `main.tex`.

## Main definitions

- `distToImage`, `bestApproxError`: point-to-image distance $d_{\mathcal{M}}(x)$ (Eq. (9)) and
  worst-case best-approximation error $\alpha_C$ (Eq. (11)).
- `IsEpsDense`, `voronoiRegion`, `voronoiVertexEstimate`: $\varepsilon$-dense discretizations
  (line 236), Voronoi regions $R_\delta$ (Eq. (13)), and Voronoi vertex error estimates
  $\max_{\delta \in \mathcal{D}} \max_{v \in V_\delta} d(\delta, v)$ (Eqs. (14), (18)).
- `IsProperSphericalVoronoiVertex`: intrinsic characterization of proper spherical Voronoi
  vertices (points lying in at least three distinct Voronoi regions).

## Main results

- `bestApproxError_eq_zero_iff_dense`, `distToImage_eq_zero_iff`,
  `bestApproxError_pos_of_not_surjective`, `epsDense_sandwich`: Section 4 characterization of
  $\alpha_C$ and the sandwich inequality
  $\alpha_C \le \sup_x \inf_{y \in \mathcal{D}} d(x, y) \le \alpha_C + \varepsilon$
  (Eqs. (10)–(12)).
- `voronoi_sup_eq_vertexEstimate_euclidean`, `voronoi_sup_eq_vertexEstimate_sphere`,
  `voronoiVertexEstimate_eq_allVertices_min`: Voronoi vertex reduction (Eqs. (14), (32)) for
  Euclidean convex-polytope cells and closed-hemisphere spherical Voronoi cells, together with the
  non-degenerate witness `voronoi_sup_eq_vertexEstimate_sphere_witness` and the full-rank
  open-hemisphere counterexample `sphericalVoronoi_openHemisphere_counterexample`.
-/

public section

namespace Papers.arxiv_2107_07378

open scoped RealInnerProductSpace

/-! ### Section 4: Best-approximation error (Eqs. (9)–(12)) -/

/-- Distance from a state `x ∈ S` to the circuit image `M = Set.range C`:
`d_M(x) = inf_{θ ∈ P} d(x, C(θ))` (Section 4, Eq. (9)). -/
noncomputable def distToImage {P S : Type*} [PseudoMetricSpace S] (C : P → S) (x : S) : ℝ :=
  ⨅ θ : P, dist x (C θ)

/-- Worst-case best-approximation error `α_C = sup_{x ∈ S} d_M(x)` (Section 4, Eq. (11)). -/
noncomputable def bestApproxError {P S : Type*} [PseudoMetricSpace S] (C : P → S) : ℝ :=
  ⨆ x : S, distToImage C x

/-- `distToImage C x` agrees with Mathlib's `Metric.infDist x (Set.range C)`. -/
theorem distToImage_eq_infDist {P S : Type*} [PseudoMetricSpace S] [Nonempty P]
    (C : P → S) (x : S) :
    distToImage C x = Metric.infDist x (Set.range C) := by
  have : Nonempty (Set.range C) := (Set.range_nonempty C).to_subtype
  rw [distToImage, Metric.infDist_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun y ↦ ?_
    rcases y.2 with ⟨θ, hθ⟩
    rw [← hθ]
    exact ciInf_le (f := fun θ' : P ↦ dist x (C θ'))
      ⟨(0 : ℝ), by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ θ
  · refine le_ciInf fun θ ↦ ?_
    exact ciInf_le (f := fun y : Set.range C ↦ dist x y.1)
      ⟨(0 : ℝ), by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ ⟨C θ, θ, rfl⟩

theorem distToImage_nonneg {P S : Type*} [PseudoMetricSpace S] (C : P → S) (x : S) :
    0 ≤ distToImage C x :=
  Real.iInf_nonneg fun _ ↦ dist_nonneg

theorem distToImage_le {P S : Type*} [PseudoMetricSpace S] (C : P → S) (x : S) (θ : P) :
    distToImage C x ≤ dist x (C θ) :=
  ciInf_le ⟨(0 : ℝ), by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ θ

theorem le_distToImage {P S : Type*} [PseudoMetricSpace S] [Nonempty P]
    {C : P → S} {x : S} {r : ℝ} (h : ∀ θ : P, r ≤ dist x (C θ)) :
    r ≤ distToImage C x :=
  le_ciInf h

theorem bddAbove_range_distToImage {P S : Type*} [PseudoMetricSpace S] [Nonempty P]
    (hS : Bornology.IsBounded (Set.univ : Set S)) (C : P → S) :
    BddAbove (Set.range (distToImage C)) := by
  rcases Metric.isBounded_iff.mp hS with ⟨R, hR⟩
  obtain ⟨θ₀⟩ := ‹Nonempty P›
  refine ⟨R, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (distToImage_le C x θ₀).trans (hR (Set.mem_univ x) (Set.mem_univ (C θ₀)))

theorem bestApproxError_nonneg {P S : Type*} [PseudoMetricSpace S]
    (C : P → S) : 0 ≤ bestApproxError C :=
  Real.iSup_nonneg (distToImage_nonneg C)

theorem distToImage_le_bestApproxError {P S : Type*} [PseudoMetricSpace S] [Nonempty P]
    (hS : Bornology.IsBounded (Set.univ : Set S)) (C : P → S) (x : S) :
    distToImage C x ≤ bestApproxError C :=
  le_ciSup (bddAbove_range_distToImage hS C) x

theorem bestApproxError_le {P S : Type*} [PseudoMetricSpace S] [Nonempty S]
    {C : P → S} {r : ℝ} (h : ∀ x : S, distToImage C x ≤ r) :
    bestApproxError C ≤ r :=
  ciSup_le h

/-- `bestApproxError C` expressed via Mathlib's `Metric.infDist`. -/
theorem bestApproxError_eq_iSup_infDist {P S : Type*} [PseudoMetricSpace S] [Nonempty P]
    (C : P → S) :
    bestApproxError C = ⨆ x : S, Metric.infDist x (Set.range C) := by
  unfold bestApproxError
  exact iSup_congr fun x ↦ distToImage_eq_infDist C x

/-- Section 4 (line 221): on a bounded state space, `α_C = 0` iff the image of `C` is dense. -/
theorem bestApproxError_eq_zero_iff_dense {P S : Type*} [MetricSpace S] [Nonempty P] [Nonempty S]
    (hS : Bornology.IsBounded (Set.univ : Set S)) (C : P → S) :
    bestApproxError C = 0 ↔ DenseRange C := by
  constructor
  · intro h0
    rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    rw [Metric.mem_closure_iff_infDist_zero (Set.range_nonempty C), ← distToImage_eq_infDist]
    exact le_antisymm (h0 ▸ distToImage_le_bestApproxError hS C x) (distToImage_nonneg C x)
  · intro hdense
    refine le_antisymm (bestApproxError_le fun x ↦ ?_) (bestApproxError_nonneg C)
    rw [distToImage_eq_infDist]
    have hx : x ∈ closure (Set.range C) := hdense x
    exact ((Metric.mem_closure_iff_infDist_zero (Set.range_nonempty C)).mp hx).le

/-- When the parameter space `P` is compact and nonempty and `C` is continuous, every state `x`
admits a best approximation `C(θ_x)` attaining `d_M(x)` (Section 4, lines 221–231). -/
theorem exists_bestApprox {P S : Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    [PseudoMetricSpace S] {C : P → S} (hC : Continuous C) (x : S) :
    ∃ θ : P, dist x (C θ) = distToImage C x := by
  have hcont : Continuous (fun θ : P ↦ dist x (C θ)) := continuous_const.dist hC
  rcases isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn with ⟨θ₀, _, hmin⟩
  refine ⟨θ₀, le_antisymm ?_ (distToImage_le C x θ₀)⟩
  exact le_distToImage fun θ ↦ hmin (Set.mem_univ θ)

/-- Section 4, Eq. (10): for compact nonempty `P` and continuous `C`,
`d_M(x) = 0 ↔ ∃ θ ∈ P, x = C(θ)`. -/
theorem distToImage_eq_zero_iff {P S : Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    [MetricSpace S] {C : P → S} (hC : Continuous C) (x : S) :
    distToImage C x = 0 ↔ ∃ θ : P, x = C θ := by
  constructor
  · intro h0
    rcases exists_bestApprox hC x with ⟨θ, hθ⟩
    rw [h0] at hθ
    exact ⟨θ, dist_eq_zero.mp hθ⟩
  · rintro ⟨θ, rfl⟩
    exact le_antisymm ((distToImage_le C (C θ) θ).trans (by simp)) (distToImage_nonneg C (C θ))

/-- Section 4 (line 225): for compact `P` and continuous `C` into a metric space, density of the
image is equivalent to surjectivity (maximal expressivity). -/
theorem denseRange_iff_surjective {P S : Type*} [TopologicalSpace P] [CompactSpace P]
    [MetricSpace S] {C : P → S} (hC : Continuous C) :
    DenseRange C ↔ Function.Surjective C := by
  constructor
  · intro hdense y
    have hclosed : IsClosed (Set.range C) := (isCompact_range hC).isClosed
    have hy : y ∈ closure (Set.range C) := hdense y
    rw [hclosed.closure_eq] at hy
    exact hy
  · intro hsurj
    rw [DenseRange, hsurj.range_eq]
    exact dense_univ

/-- Section 4 (lines 225–229): if `P` is compact and nonempty, `S` is bounded, and `C` is
continuous, then `α_C = 0 ↔ Surjective C`. -/
theorem bestApproxError_eq_zero_iff_surjective {P S : Type*} [TopologicalSpace P] [CompactSpace P]
    [Nonempty P] [MetricSpace S] [Nonempty S] (hS : Bornology.IsBounded (Set.univ : Set S))
    {C : P → S} (hC : Continuous C) :
    bestApproxError C = 0 ↔ Function.Surjective C :=
  (bestApproxError_eq_zero_iff_dense hS C).trans (denseRange_iff_surjective hC)

/-- Section 4 (lines 225–229): if `P` is compact and nonempty, `S` is bounded, and `C` is
continuous and not maximally expressive, then `α_C > 0`. -/
theorem bestApproxError_pos_of_not_surjective {P S : Type*} [TopologicalSpace P] [CompactSpace P]
    [Nonempty P] [MetricSpace S] [Nonempty S] (hS : Bornology.IsBounded (Set.univ : Set S))
    {C : P → S} (hC : Continuous C) (hns : ¬ Function.Surjective C) :
    0 < bestApproxError C := by
  have hne : bestApproxError C ≠ 0 := by
    rwa [ne_eq, bestApproxError_eq_zero_iff_surjective hS hC]
  exact lt_of_le_of_ne (bestApproxError_nonneg C) hne.symm

/-- First characterizing property of `α_C` (Section 4, line 231): every best-approximation `C(θ_x)`
of `x ∈ S` satisfies `d(x, C(θ_x)) ≤ α_C`. -/
theorem bestApprox_le_bestApproxError {P S : Type*} [PseudoMetricSpace S] [Nonempty P]
    (hS : Bornology.IsBounded (Set.univ : Set S)) (C : P → S) {x : S} {θx : P}
    (hbest : dist x (C θx) = distToImage C x) :
    dist x (C θx) ≤ bestApproxError C :=
  hbest ▸ distToImage_le_bestApproxError hS C x

/-- Second characterizing property of `α_C` (Section 4, line 232): for every `α < α_C` there
exists `x ∈ S` whose best-approximation `C(θ_x)` satisfies `d(x, C(θ_x)) > α`. -/
theorem exists_bestApprox_gt_of_lt_bestApproxError {P S : Type*} [TopologicalSpace P]
    [CompactSpace P] [Nonempty P] [PseudoMetricSpace S] [Nonempty S]
    {C : P → S} (hC : Continuous C) {α : ℝ} (hα : α < bestApproxError C) :
    ∃ x : S, ∃ θx : P, dist x (C θx) = distToImage C x ∧ α < dist x (C θx) := by
  rcases exists_lt_of_lt_ciSup hα with ⟨x, hx⟩
  rcases exists_bestApprox hC x with ⟨θx, hθx⟩
  exact ⟨x, θx, hθx, hθx.symm ▸ hx⟩

/-- `D` is an `ε`-dense approximation of `M = Set.range C` iff `D ⊆ Set.range C` and
`sup_{x ∈ M} inf_{y ∈ D} d(x, y) < ε` (Section 4, line 236). -/
def IsEpsDense {P S : Type*} [PseudoMetricSpace S] (C : P → S) (D : Set S) (ε : ℝ) : Prop :=
  D ⊆ Set.range C ∧ (⨆ θ : P, Metric.infDist (C θ) D) < ε

theorem IsEpsDense.intro {P S : Type*} [PseudoMetricSpace S] {C : P → S} {D : Set S} {ε : ℝ}
    (hsub : D ⊆ Set.range C) (hlt : (⨆ θ : P, Metric.infDist (C θ) D) < ε) :
    IsEpsDense C D ε :=
  ⟨hsub, hlt⟩

theorem bddAbove_range_infDist {S : Type*} [PseudoMetricSpace S]
    (hS : Bornology.IsBounded (Set.univ : Set S)) {D : Set S} (hD : D.Nonempty) :
    BddAbove (Set.range fun x : S ↦ Metric.infDist x D) := by
  rcases Metric.isBounded_iff.mp hS with ⟨R, hR⟩
  rcases hD with ⟨y₀, hy₀⟩
  refine ⟨R, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (Metric.infDist_le_dist_of_mem hy₀).trans (hR (Set.mem_univ x) (Set.mem_univ y₀))

/-- Section 4, Eq. (12): for any nonempty `ε`-dense approximation `D` of `M = Set.range C` in a
bounded state space, `α_C ≤ sup_{x ∈ S} inf_{y ∈ D} d(x, y) ≤ α_C + ε`. -/
theorem epsDense_sandwich {P S : Type*} [PseudoMetricSpace S] [Nonempty P] [Nonempty S]
    (hS : Bornology.IsBounded (Set.univ : Set S)) {C : P → S} {D : Set S} {ε : ℝ}
    (hDne : D.Nonempty) (hD : IsEpsDense C D ε) :
    bestApproxError C ≤ (⨆ x : S, Metric.infDist x D) ∧
      (⨆ x : S, Metric.infDist x D) ≤ bestApproxError C + ε := by
  have hbdd_inf : BddAbove (Set.range fun x : S ↦ Metric.infDist x D) :=
    bddAbove_range_infDist hS hDne
  have hbdd_C : BddAbove (Set.range fun θ : P ↦ Metric.infDist (C θ) D) := by
    rcases hbdd_inf with ⟨R, hR⟩
    exact ⟨R, by rintro _ ⟨θ, rfl⟩; exact hR ⟨C θ, rfl⟩⟩
  have : Nonempty D := hDne.to_subtype
  constructor
  · refine bestApproxError_le fun x ↦ ?_
    rw [distToImage_eq_infDist]
    exact (Metric.infDist_le_infDist_of_subset hD.1 hDne).trans (le_ciSup hbdd_inf x)
  · refine ciSup_le fun x ↦ ?_
    have hx_le : Metric.infDist x D ≤ distToImage C x + ε := by
      have hθ : ∀ θ : P, Metric.infDist x D - ε ≤ dist x (C θ) := by
        intro θ
        have htri : Metric.infDist x D - dist x (C θ) ≤ Metric.infDist (C θ) D := by
          rw [Metric.infDist_eq_iInf (x := C θ)]
          refine le_ciInf fun y ↦ ?_
          have h1 : Metric.infDist x D ≤ dist x y.1 := Metric.infDist_le_dist_of_mem y.2
          have h2 : dist x y.1 ≤ dist x (C θ) + dist (C θ) y.1 := dist_triangle x (C θ) y.1
          linarith
        have hε : Metric.infDist (C θ) D ≤ ε := (le_ciSup hbdd_C θ).trans hD.2.le
        linarith
      linarith [le_distToImage hθ]
    linarith [distToImage_le_bestApproxError hS C x]

/-! ### Voronoi regions and vertex reduction (Section 4, Eqs. (13)–(14); Section 8, Eq. (32)) -/

/-- Voronoi region `R_δ = {x ∈ S | ∀ δ' ∈ D, d(x, δ) ≤ d(x, δ')}` (Section 4, Eq. (13)). -/
def voronoiRegion {S : Type*} [PseudoMetricSpace S] (D : Finset S) (δ : S) : Set S :=
  {x : S | ∀ δ' ∈ D, dist x δ ≤ dist x δ'}

theorem mem_voronoiRegion_iff_eq_inf' {S : Type*} [PseudoMetricSpace S] {D : Finset S}
    (hD : D.Nonempty) {δ : S} (hδ : δ ∈ D) (x : S) :
    x ∈ voronoiRegion D δ ↔ dist x δ = D.inf' hD (fun δ' ↦ dist x δ') := by
  constructor
  · intro hx
    exact le_antisymm (Finset.le_inf' hD _ fun δ' hδ' ↦ hx δ' hδ')
      (Finset.inf'_le (fun δ' ↦ dist x δ') hδ)
  · intro heq δ' hδ'
    rw [heq]
    exact Finset.inf'_le (fun δ' ↦ dist x δ') hδ'

theorem infDist_finset_eq_inf' {S : Type*} [PseudoMetricSpace S] {D : Finset S} (hD : D.Nonempty)
    (x : S) :
    Metric.infDist x (D : Set S) = D.inf' hD (fun δ ↦ dist x δ) := by
  have : Nonempty (D : Set S) := hD.to_set.to_subtype
  rw [Metric.infDist_eq_iInf]
  refine le_antisymm ?_ ?_
  · rcases Finset.exists_mem_eq_inf' hD (fun δ ↦ dist x δ) with ⟨δ, hδ, hmin⟩
    rw [hmin]
    exact ciInf_le (f := fun y : (D : Set S) ↦ dist x y.1)
      ⟨(0 : ℝ), by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ ⟨δ, hδ⟩
  · refine le_ciInf fun ⟨δ, hδ⟩ ↦ ?_
    exact Finset.inf'_le (fun δ' ↦ dist x δ') hδ

theorem mem_voronoiRegion_iff_eq_infDist {S : Type*} [PseudoMetricSpace S] {D : Finset S}
    (hD : D.Nonempty) {δ : S} (hδ : δ ∈ D) (x : S) :
    x ∈ voronoiRegion D δ ↔ dist x δ = Metric.infDist x (D : Set S) := by
  rw [infDist_finset_eq_inf' hD x, mem_voronoiRegion_iff_eq_inf' hD hδ x]

theorem iUnion_voronoiRegion {S : Type*} [PseudoMetricSpace S] {D : Finset S} (hD : D.Nonempty) :
    ⋃ δ ∈ D, voronoiRegion D δ = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases Finset.exists_mem_eq_inf' hD (fun δ ↦ dist x δ) with ⟨δ, hδ, hmin⟩
  exact ⟨δ, hδ, (mem_voronoiRegion_iff_eq_inf' hD hδ x).mpr hmin.symm⟩

/-- Voronoi vertex error estimate `max_{δ ∈ D} max_{v ∈ V_δ} d(δ, v)`
(Section 4, Eq. (14); Section 5, Eq. (18)). -/
noncomputable def voronoiVertexEstimate {S : Type*} [PseudoMetricSpace S]
    (D : Finset S) (hD : D.Nonempty) (V : S → Finset S) (hV : ∀ δ ∈ D, (V δ).Nonempty) : ℝ :=
  D.attach.sup' (Finset.attach_nonempty_iff.mpr hD)
    fun δ ↦ (V δ.1).sup' (hV δ.1 δ.2) (fun v ↦ dist δ.1 v)

theorem le_voronoiVertexEstimate {S : Type*} [PseudoMetricSpace S]
    (D : Finset S) (hD : D.Nonempty) (V : S → Finset S) (hV : ∀ δ ∈ D, (V δ).Nonempty)
    {δ : S} (hδ : δ ∈ D) {v : S} (hv : v ∈ V δ) :
    dist δ v ≤ voronoiVertexEstimate D hD V hV := by
  have h1 : dist δ v ≤ (V δ).sup' (hV δ hδ) (fun w ↦ dist δ w) :=
    Finset.le_sup' (fun w ↦ dist δ w) hv
  have h2 : (V δ).sup' (hV δ hδ) (fun w ↦ dist δ w) ≤ voronoiVertexEstimate D hD V hV :=
    Finset.le_sup' (f := fun δ' : {x // x ∈ D} ↦ (V δ'.1).sup' (hV δ'.1 δ'.2) (fun w ↦ dist δ'.1 w))
      (Finset.mem_attach D ⟨δ, hδ⟩)
  exact h1.trans h2

theorem voronoiVertexEstimate_le {S : Type*} [PseudoMetricSpace S]
    {D : Finset S} {hD : D.Nonempty} {V : S → Finset S} {hV : ∀ δ ∈ D, (V δ).Nonempty} {r : ℝ}
    (h : ∀ δ ∈ D, ∀ v ∈ V δ, dist δ v ≤ r) :
    voronoiVertexEstimate D hD V hV ≤ r := by
  refine Finset.sup'_le _ _ fun δ _ ↦ ?_
  exact Finset.sup'_le (hV δ.1 δ.2) _ fun v hv ↦ h δ.1 δ.2 v hv

/-- Section 8, Eq. (32): comparing every Voronoi vertex in `V = ⋃_{δ ∈ D} V_δ` against all samples
in `D` yields the exact same value as `max_{δ ∈ D} max_{v ∈ V_δ} d(δ, v)`. -/
theorem voronoiVertexEstimate_eq_allVertices_min {S : Type*} [PseudoMetricSpace S] [DecidableEq S]
    (D : Finset S) (hD : D.Nonempty) (V : S → Finset S) (hV : ∀ δ ∈ D, (V δ).Nonempty)
    (hmem : ∀ δ ∈ D, ∀ v ∈ V δ, v ∈ voronoiRegion D δ) :
    voronoiVertexEstimate D hD V hV =
      (D.biUnion V).sup' (by
        rcases hD with ⟨δ, hδ⟩
        rcases hV δ hδ with ⟨v, hv⟩
        exact ⟨v, Finset.mem_biUnion.mpr ⟨δ, hδ, hv⟩⟩)
        (fun v ↦ D.inf' hD (fun δ ↦ dist v δ)) := by
  set Vall := D.biUnion V
  have hVall : Vall.Nonempty := by
    rcases hD with ⟨δ, hδ⟩
    rcases hV δ hδ with ⟨v, hv⟩
    exact ⟨v, Finset.mem_biUnion.mpr ⟨δ, hδ, hv⟩⟩
  refine le_antisymm ?_ ?_
  · refine voronoiVertexEstimate_le fun δ hδ v hv ↦ ?_
    have hv_mem : v ∈ Vall := Finset.mem_biUnion.mpr ⟨δ, hδ, hv⟩
    have hreg : dist v δ = D.inf' hD (fun δ' ↦ dist v δ') :=
      (mem_voronoiRegion_iff_eq_inf' hD hδ v).mp (hmem δ hδ v hv)
    rw [dist_comm, hreg]
    exact Finset.le_sup' (fun w ↦ D.inf' hD (fun δ' ↦ dist w δ')) hv_mem
  · refine Finset.sup'_le hVall _ fun v hv ↦ ?_
    rcases Finset.mem_biUnion.mp hv with ⟨δ, hδ, hvδ⟩
    have hreg : dist v δ = D.inf' hD (fun δ' ↦ dist v δ') :=
      (mem_voronoiRegion_iff_eq_inf' hD hδ v).mp (hmem δ hδ v hvδ)
    rw [← hreg, dist_comm]
    exact le_voronoiVertexEstimate D hD V hV hδ hvδ

/-- Section 4, Eq. (14) for Euclidean convex-polytope cells: on any bounded region `Ω` of a real
normed space whose Voronoi cells `R_δ ∩ Ω` are contained in `convexHull ℝ (V δ)` with vertices
`V δ ⊆ R_δ ∩ Ω`, `sup_{x ∈ Ω} inf_{y ∈ D} ‖x - y‖ = max_{δ ∈ D} max_{v ∈ V_δ} ‖δ - v‖`. -/
theorem voronoi_sup_eq_vertexEstimate_euclidean {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} (hΩne : Ω.Nonempty) (hΩbdd : Bornology.IsBounded Ω)
    (D : Finset E) (hD : D.Nonempty) (V : E → Finset E) (hV : ∀ δ ∈ D, (V δ).Nonempty)
    (hVsub : ∀ δ ∈ D, ∀ v ∈ V δ, v ∈ voronoiRegion D δ ∧ v ∈ Ω)
    (hcell : ∀ δ ∈ D, voronoiRegion D δ ∩ Ω ⊆ convexHull ℝ (V δ : Set E)) :
    sSup ((fun x : E ↦ Metric.infDist x (D : Set E)) '' Ω) =
      voronoiVertexEstimate D hD V hV := by
  have hbdd : BddAbove ((fun x : E ↦ Metric.infDist x (D : Set E)) '' Ω) := by
    rcases hD with ⟨δ₀, hδ₀⟩
    rcases Metric.isBounded_iff.mp (hΩbdd.insert δ₀) with ⟨R, hR⟩
    refine ⟨R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hδ₀).trans (hR (Set.mem_insert_of_mem _ hx)
      (Set.mem_insert _ _))
  refine le_antisymm ?_ ?_
  · refine csSup_le (hΩne.image _) ?_
    rintro _ ⟨x, hxΩ, rfl⟩
    dsimp only
    have hcov : x ∈ ⋃ δ ∈ D, voronoiRegion D δ := by rw [iUnion_voronoiRegion hD]; trivial
    rcases Set.mem_iUnion₂.mp hcov with ⟨δ, hδ, hxR⟩
    rw [← (mem_voronoiRegion_iff_eq_infDist hD hδ x).mp hxR, dist_comm]
    have hconv : x ∈ convexHull ℝ (V δ : Set E) := hcell δ hδ ⟨hxR, hxΩ⟩
    rw [mem_convexHull_iff_exists_fintype] at hconv
    rcases hconv with ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hcomb⟩
    have hsub : x - δ = ∑ i : ι, w i • (z i - δ) := by
      rw [← hcomb]
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
    calc dist δ x = ‖x - δ‖ := by rw [dist_comm, dist_eq_norm]
      _ = ‖∑ i : ι, w i • (z i - δ)‖ := by rw [hsub]
      _ ≤ ∑ i : ι, ‖w i • (z i - δ)‖ := norm_sum_le _ _
      _ = ∑ i : ι, w i * dist δ (z i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hw_nn i), dist_comm, dist_eq_norm]
      _ ≤ ∑ i : ι, w i * voronoiVertexEstimate D hD V hV := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn i)
        exact le_voronoiVertexEstimate D hD V hV hδ (hz_mem i)
      _ = voronoiVertexEstimate D hD V hV := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
  · refine voronoiVertexEstimate_le fun δ hδ v hv ↦ ?_
    rcases hVsub δ hδ v hv with ⟨hvR, hvΩ⟩
    rw [dist_comm, (mem_voronoiRegion_iff_eq_infDist hD hδ v).mp hvR]
    exact le_csSup hbdd ⟨v, hvΩ, rfl⟩

/-- On `OrthodromicSphere E`, orthodromic distance ordering reverses real inner-product ordering. -/
theorem inner_ge_iff_dist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x a b : OrthodromicSphere E) :
    dist x a ≤ dist x b ↔ inner ℝ x.val b.val ≤ inner ℝ x.val a.val := by
  rw [OrthodromicSphere.dist_eq_arccos, OrthodromicSphere.dist_eq_arccos]
  have ha1 : -1 ≤ inner ℝ x.val a.val := by
    have h := abs_real_inner_le_norm x.val a.val
    rw [x.norm_eq_one, a.norm_eq_one, mul_one] at h
    exact (abs_le.mp h).1
  have hb2 : inner ℝ x.val b.val ≤ 1 := by
    have h := abs_real_inner_le_norm x.val b.val
    rw [x.norm_eq_one, b.norm_eq_one, mul_one] at h
    exact (abs_le.mp h).2
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := Real.arccos_lt_arccos ha1 hlt hb2
    linarith
  · exact Real.arccos_le_arccos

/-- Closed-hemisphere criterion on `OrthodromicSphere E`: if `0 ∈ convexHull ℝ (val '' D)`,
then every point `x` in a Voronoi cell `R_δ` satisfies `0 ≤ ⟨δ, x⟩` (equivalently
`d(δ, x) ≤ π / 2`). -/
theorem inner_nonneg_of_zero_mem_convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Finset (OrthodromicSphere E)}
    (h0 : (0 : E) ∈ convexHull ℝ (OrthodromicSphere.val '' (D : Set (OrthodromicSphere E))))
    {δ : OrthodromicSphere E} {x : OrthodromicSphere E} (hx : x ∈ voronoiRegion D δ) :
    0 ≤ inner ℝ δ.val x.val := by
  rw [mem_convexHull_iff_exists_fintype] at h0
  rcases h0 with ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hcomb⟩
  by_contra hlt
  push Not at hlt
  have hneg : ∀ δ' ∈ D, inner ℝ δ'.val x.val < 0 := by
    intro δ' hδ'
    have hinner_le : inner ℝ x.val δ'.val ≤ inner ℝ x.val δ.val :=
      (inner_ge_iff_dist_le x δ δ').mp (hx δ' hδ')
    rw [← real_inner_comm x.val δ'.val, ← real_inner_comm x.val δ.val] at hinner_le
    exact lt_of_le_of_lt hinner_le hlt
  have hle_zero : ∀ i : ι, w i * inner ℝ (z i) x.val ≤ 0 := by
    intro i
    rcases hz_mem i with ⟨δ', hδ', hz⟩
    rw [← hz]
    exact mul_nonpos_of_nonneg_of_nonpos (hw_nn i) (hneg δ' hδ').le
  have hex : ∃ i : ι, 0 < w i := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : ι, w i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hw_nn i)
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  rcases hz_mem i₀ with ⟨δ₀, hδ₀, hz₀⟩
  have hstrict : w i₀ * inner ℝ (z i₀) x.val < 0 := by
    rw [← hz₀]
    exact mul_neg_of_pos_of_neg hi₀ (hneg δ₀ hδ₀)
  classical
  have hsum_neg : ∑ i : ι, w i * inner ℝ (z i) x.val < 0 := by
    calc ∑ i : ι, w i * inner ℝ (z i) x.val
        = w i₀ * inner ℝ (z i₀) x.val +
            ∑ i ∈ Finset.univ.erase i₀, w i * inner ℝ (z i) x.val :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
      _ < 0 + 0 := add_lt_add_of_lt_of_le hstrict
          (Finset.sum_nonpos fun i _ ↦ hle_zero i)
      _ = 0 := add_zero 0
  have hsum_zero : ∑ i : ι, w i * inner ℝ (z i) x.val = 0 := by
    have h1 : inner ℝ (∑ i : ι, w i • z i) x.val = 0 := by rw [hcomb, inner_zero_left]
    rw [sum_inner] at h1
    simpa [real_inner_smul_left] using h1
  linarith

/-- Section 4, Eq. (14) on the unit sphere `OrthodromicSphere E`: if `0 ∈ convexHull ℝ (val '' D)`
(no open hemisphere is empty) and each spherical Voronoi cell `R_δ` lies in the nonnegative cone
spanned by its vertex set `V_δ ⊆ R_δ`, then
`sup_{x ∈ S} inf_{y ∈ D} d(x, y) = max_{δ ∈ D} max_{v ∈ V_δ} d(δ, v)`. -/
theorem voronoi_sup_eq_vertexEstimate_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (D : Finset (OrthodromicSphere E)) (hD : D.Nonempty)
    (h0 : (0 : E) ∈ convexHull ℝ (OrthodromicSphere.val '' (D : Set (OrthodromicSphere E))))
    (V : OrthodromicSphere E → Finset (OrthodromicSphere E))
    (hV : ∀ δ ∈ D, (V δ).Nonempty)
    (hVsub : ∀ δ ∈ D, ∀ v ∈ V δ, v ∈ voronoiRegion D δ)
    (hcone : ∀ δ ∈ D, ∀ x ∈ voronoiRegion D δ,
      ∃ c : V δ → ℝ, (∀ v, 0 ≤ c v) ∧ x.val = ∑ v : V δ, c v • v.1.val) :
    (⨆ x : OrthodromicSphere E, Metric.infDist x (D : Set (OrthodromicSphere E))) =
      voronoiVertexEstimate D hD V hV := by
  have : Nonempty (OrthodromicSphere E) := ⟨hD.choose⟩
  have hbdd : BddAbove (Set.range fun x : OrthodromicSphere E ↦
      Metric.infDist x (D : Set (OrthodromicSphere E))) :=
    bddAbove_range_infDist OrthodromicSphere.isBounded_univ hD.to_set
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun x ↦ ?_
    have hcov : x ∈ ⋃ δ ∈ D, voronoiRegion D δ := by rw [iUnion_voronoiRegion hD]; trivial
    rcases Set.mem_iUnion₂.mp hcov with ⟨δ, hδ, hxR⟩
    rw [← (mem_voronoiRegion_iff_eq_infDist hD hδ x).mp hxR, dist_comm]
    rcases hcone δ hδ x hxR with ⟨c, hc_nn, hx_eq⟩
    rcases Finset.exists_mem_eq_inf' (hV δ hδ) (fun v ↦ inner ℝ δ.val v.val) with
      ⟨v₀, hv₀, hv₀_min⟩
    have hv₀_nn : 0 ≤ inner ℝ δ.val v₀.val :=
      inner_nonneg_of_zero_mem_convexHull h0 (hVsub δ hδ v₀ hv₀)
    have hsum_ge_one : 1 ≤ ∑ v : V δ, c v := by
      calc (1 : ℝ) = ‖x.val‖ := x.norm_eq_one.symm
        _ = ‖∑ v : V δ, c v • v.1.val‖ := by rw [hx_eq]
        _ ≤ ∑ v : V δ, ‖c v • v.1.val‖ := norm_sum_le _ _
        _ = ∑ v : V δ, c v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hc_nn v), v.1.norm_eq_one, mul_one]
    have hinner_ge : inner ℝ δ.val v₀.val ≤ inner ℝ δ.val x.val := by
      calc inner ℝ δ.val v₀.val
          = 1 * inner ℝ δ.val v₀.val := (one_mul _).symm
        _ ≤ (∑ v : V δ, c v) * inner ℝ δ.val v₀.val :=
            mul_le_mul_of_nonneg_right hsum_ge_one hv₀_nn
        _ = ∑ v : V δ, c v * inner ℝ δ.val v₀.val := Finset.sum_mul _ _ _
        _ ≤ ∑ v : V δ, c v * inner ℝ δ.val v.1.val := by
            refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hc_nn v)
            rw [← hv₀_min]
            exact Finset.inf'_le (fun w ↦ inner ℝ δ.val w.val) v.2
        _ = inner ℝ δ.val (∑ v : V δ, c v • v.1.val) := by
            rw [inner_sum]
            refine Finset.sum_congr rfl fun v _ ↦ (real_inner_smul_right _ _ _).symm
        _ = inner ℝ δ.val x.val := by rw [hx_eq]
    have hdist_le : dist δ x ≤ dist δ v₀ := by
      rw [OrthodromicSphere.dist_eq_arccos, OrthodromicSphere.dist_eq_arccos]
      exact Real.arccos_le_arccos hinner_ge
    exact hdist_le.trans (le_voronoiVertexEstimate D hD V hV hδ hv₀)
  · refine voronoiVertexEstimate_le fun δ hδ v hv ↦ ?_
    rw [dist_comm, (mem_voronoiRegion_iff_eq_infDist hD hδ v).mp (hVsub δ hδ v hv)]
    exact le_ciSup hbdd v

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_fin3 (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private noncomputable def mkSphere2 (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    OrthodromicSphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨WithLp.toLp 2 ![a, b], by
    have hsq : ‖WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact h
    nlinarith [norm_nonneg (WithLp.toLp 2 (![a, b] : Fin 2 → ℝ))]⟩

private lemma mkSphere2_zero (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (mkSphere2 a b h).val.ofLp 0 = a := by rfl

private lemma mkSphere2_one (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (mkSphere2 a b h).val.ofLp 1 = b := by rfl

private lemma inner_mkSphere2 (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    inner ℝ x (mkSphere2 a b h).val = x.ofLp 0 * a + x.ofLp 1 * b := by
  rw [inner_fin2, mkSphere2_zero, mkSphere2_one]

private noncomputable def mkSphere3 (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    OrthodromicSphere (EuclideanSpace ℝ (Fin 3)) :=
  ⟨WithLp.toLp 2 ![a, b, c], by
    have hsq : ‖WithLp.toLp 2 (![a, b, c] : Fin 3 → ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact h
    nlinarith [norm_nonneg (WithLp.toLp 2 (![a, b, c] : Fin 3 → ℝ))]⟩

private lemma mkSphere3_zero (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (mkSphere3 a b c h).val.ofLp 0 = a := by rfl

private lemma mkSphere3_one (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (mkSphere3 a b c h).val.ofLp 1 = b := by rfl

private lemma mkSphere3_two (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (mkSphere3 a b c h).val.ofLp 2 = c := by rfl

private lemma inner_mkSphere3 (x : EuclideanSpace ℝ (Fin 3)) (a b c : ℝ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    inner ℝ x (mkSphere3 a b c h).val = x.ofLp 0 * a + x.ofLp 1 * b + x.ofLp 2 * c := by
  rw [inner_fin3, mkSphere3_zero, mkSphere3_one, mkSphere3_two]

/-- Unconditional non-degenerate joint-hypothesis witness for
`voronoi_sup_eq_vertexEstimate_sphere`: the 4 cardinal poles `±e₀, ±e₁` on `S¹` (`dim = 2`)
satisfy `0 ∈ convexHull`, conic generation by the 4 diagonal vertices `(±1/√2, ±1/√2)`, and
achieve exact Voronoi error `π / 4`. -/
theorem voronoi_sup_eq_vertexEstimate_sphere_witness :
    ∃ (D : Finset (OrthodromicSphere (EuclideanSpace ℝ (Fin 2))))
      (hD : D.Nonempty)
      (V : OrthodromicSphere (EuclideanSpace ℝ (Fin 2)) →
        Finset (OrthodromicSphere (EuclideanSpace ℝ (Fin 2))))
      (hV : ∀ δ ∈ D, (V δ).Nonempty),
      D.card = 4 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        convexHull ℝ (OrthodromicSphere.val '' (D : Set _)) ∧
      (∀ δ ∈ D, ∀ v ∈ V δ, v ∈ voronoiRegion D δ) ∧
      (⨆ x : OrthodromicSphere (EuclideanSpace ℝ (Fin 2)), Metric.infDist x (D : Set _)) =
        voronoiVertexEstimate D hD V hV ∧
      voronoiVertexEstimate D hD V hV = Real.pi / 4 := by
  classical
  let e0p := mkSphere2 1 0 (by norm_num)
  let e0m := mkSphere2 (-1) 0 (by norm_num)
  let e1p := mkSphere2 0 1 (by norm_num)
  let e1m := mkSphere2 0 (-1) (by norm_num)
  let r : ℝ := Real.sqrt 2 / 2
  have hr2 : r ^ 2 = 1 / 2 := by
    dsimp only [r]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hr_pos : 0 < r := by positivity
  let dpp := mkSphere2 r r (by nlinarith [hr2])
  let dpm := mkSphere2 r (-r) (by nlinarith [hr2])
  let dmp := mkSphere2 (-r) r (by nlinarith [hr2])
  let dmm := mkSphere2 (-r) (-r) (by nlinarith [hr2])
  let D : Finset (OrthodromicSphere (EuclideanSpace ℝ (Fin 2))) := {e0p, e0m, e1p, e1m}
  have h01 : e0p ≠ e0m := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 0) h
    rw [mkSphere2_zero, mkSphere2_zero] at this; norm_num at this
  have h02 : e0p ≠ e1p := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 0) h
    rw [mkSphere2_zero, mkSphere2_zero] at this; norm_num at this
  have h03 : e0p ≠ e1m := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 0) h
    rw [mkSphere2_zero, mkSphere2_zero] at this; norm_num at this
  have h12 : e0m ≠ e1p := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 0) h
    rw [mkSphere2_zero, mkSphere2_zero] at this; norm_num at this
  have h13 : e0m ≠ e1m := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 0) h
    rw [mkSphere2_zero, mkSphere2_zero] at this; norm_num at this
  have h23 : e1p ≠ e1m := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 1) h
    rw [mkSphere2_one, mkSphere2_one] at this; norm_num at this
  have hDcard : D.card = 4 := by simp [D, h01, h02, h03, h12, h13, h23]
  have hDne : D.Nonempty := ⟨e0p, by simp [D]⟩
  have h0mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ (OrthodromicSphere.val '' (D : Set _)) := by
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨Fin 2, inferInstance, fun _ ↦ (1 / 2 : ℝ), ![e0p.val, e0m.val],
      fun _ ↦ by norm_num, by simp, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact ⟨e0p, by simp [D], rfl⟩
      · exact ⟨e0m, by simp [D], rfl⟩
    · ext i; fin_cases i
      · simp [Fin.sum_univ_two, e0p, e0m, mkSphere2_zero]
      · simp [Fin.sum_univ_two, e0p, e0m, mkSphere2_one]
  let V : OrthodromicSphere (EuclideanSpace ℝ (Fin 2)) →
      Finset (OrthodromicSphere (EuclideanSpace ℝ (Fin 2))) := fun δ ↦
    if δ = e0p then {dpp, dpm}
    else if δ = e0m then {dmp, dmm}
    else if δ = e1p then {dpp, dmp}
    else {dpm, dmm}
  have hVne : ∀ δ ∈ D, (V δ).Nonempty := by
    intro δ _; dsimp only [V]; split_ifs <;> simp
  have hdist_r : Real.arccos r = Real.pi / 4 := by
    rw [show r = Real.cos (Real.pi / 4) by rw [Real.cos_pi_div_four]]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hVsub_and_dist : ∀ δ ∈ D, ∀ v ∈ V δ,
      v ∈ voronoiRegion D δ ∧ dist δ v = Real.pi / 4 := by
    intro δ hδ v hv
    have hcheck : inner ℝ δ.val v.val = r ∧ ∀ δ' ∈ D, inner ℝ v.val δ'.val ≤ r := by
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hδ
      rcases hδ with rfl | rfl | rfl | rfl
      · simp only [V, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · refine ⟨by rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; ring, fun δ' hδ' ↦ ?_⟩
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hδ'
          rcases hδ' with rfl | rfl | rfl | rfl <;>
            (rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; linarith)
        · refine ⟨by rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; ring, fun δ' hδ' ↦ ?_⟩
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hδ'
          rcases hδ' with rfl | rfl | rfl | rfl <;>
            (rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; linarith)
      · simp only [V, h01.symm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · refine ⟨by rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; ring, fun δ' hδ' ↦ ?_⟩
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hδ'
          rcases hδ' with rfl | rfl | rfl | rfl <;>
            (rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; linarith)
        · refine ⟨by rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; ring, fun δ' hδ' ↦ ?_⟩
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hδ'
          rcases hδ' with rfl | rfl | rfl | rfl <;>
            (rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; linarith)
      · simp only [V, h02.symm, h12.symm, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · refine ⟨by rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; ring, fun δ' hδ' ↦ ?_⟩
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hδ'
          rcases hδ' with rfl | rfl | rfl | rfl <;>
            (rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; linarith)
        · refine ⟨by rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; ring, fun δ' hδ' ↦ ?_⟩
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hδ'
          rcases hδ' with rfl | rfl | rfl | rfl <;>
            (rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; linarith)
      · simp only [V, h03.symm, h13.symm, h23.symm, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · refine ⟨by rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; ring, fun δ' hδ' ↦ ?_⟩
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hδ'
          rcases hδ' with rfl | rfl | rfl | rfl <;>
            (rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; linarith)
        · refine ⟨by rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; ring, fun δ' hδ' ↦ ?_⟩
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hδ'
          rcases hδ' with rfl | rfl | rfl | rfl <;>
            (rw [inner_mkSphere2, mkSphere2_zero, mkSphere2_one]; linarith)
    refine ⟨fun δ' hδ' ↦ ?_, by rw [OrthodromicSphere.dist_eq_arccos, hcheck.1, hdist_r]⟩
    rw [inner_ge_iff_dist_le, real_inner_comm δ.val v.val, hcheck.1]
    exact hcheck.2 δ' hδ'
  have hdpp_dpm : dpp ≠ dpm := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 1) h
    rw [mkSphere2_one, mkSphere2_one] at this; linarith
  have hdmp_dmm : dmp ≠ dmm := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 1) h
    rw [mkSphere2_one, mkSphere2_one] at this; linarith
  have hdpp_dmp : dpp ≠ dmp := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 0) h
    rw [mkSphere2_zero, mkSphere2_zero] at this; linarith
  have hdpm_dmm : dpm ≠ dmm := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 0) h
    rw [mkSphere2_zero, mkSphere2_zero] at this; linarith
  have hcone : ∀ δ ∈ D, ∀ x ∈ voronoiRegion D δ,
      ∃ c : V δ → ℝ, (∀ v, 0 ≤ c v) ∧ x.val = ∑ v : V δ, c v • v.1.val := by
    intro δ hδ x hx
    have hx_le : ∀ δ' ∈ D, inner ℝ x.val δ'.val ≤ inner ℝ x.val δ.val :=
      fun δ' hδ' ↦ (inner_ge_iff_dist_le x δ δ').mp (hx δ' hδ')
    set a := x.val.ofLp 0
    set b := x.val.ofLp 1
    have h0 : inner ℝ x.val e0p.val = a := by rw [inner_mkSphere2]; ring
    have h1 : inner ℝ x.val e0m.val = -a := by rw [inner_mkSphere2]; ring
    have h2 : inner ℝ x.val e1p.val = b := by rw [inner_mkSphere2]; ring
    have h3 : inner ℝ x.val e1m.val = -b := by rw [inner_mkSphere2]; ring
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hδ
    rcases hδ with rfl | rfl | rfl | rfl
    · have hab1 : b ≤ a := by linarith [hx_le e1p (by simp [D]), h0, h2]
      have hab2 : -b ≤ a := by linarith [hx_le e1m (by simp [D]), h0, h3]
      refine ⟨fun v ↦ if v.1 = dpp then (a + b) / (2 * r) else (a - b) / (2 * r),
        fun v ↦ by dsimp only; split_ifs <;> exact div_nonneg (by linarith) (by positivity), ?_⟩
      have hVeq : V e0p = {dpp, dpm} := by simp [V]
      have hsum : (∑ v : V e0p, (if v.1 = dpp then (a + b) / (2 * r) else (a - b) / (2 * r)) •
          v.1.val) = ((a + b) / (2 * r)) • dpp.val + ((a - b) / (2 * r)) • dpm.val := by
        rw [Finset.sum_coe_sort (V e0p)
          (fun u ↦ (if u = dpp then (a + b) / (2 * r) else (a - b) / (2 * r)) • u.val),
          hVeq, Finset.sum_pair hdpp_dpm]
        simp [hdpp_dpm.symm]
      rw [hsum]; ext i; fin_cases i
      · change a = ((a + b) / (2 * r)) * dpp.val.ofLp 0 + ((a - b) / (2 * r)) * dpm.val.ofLp 0
        rw [mkSphere2_zero, mkSphere2_zero]; field_simp [hr_pos.ne']; ring
      · change b = ((a + b) / (2 * r)) * dpp.val.ofLp 1 + ((a - b) / (2 * r)) * dpm.val.ofLp 1
        rw [mkSphere2_one, mkSphere2_one]; field_simp [hr_pos.ne']; ring
    · have hab1 : b ≤ -a := by linarith [hx_le e1p (by simp [D]), h1, h2]
      have hab2 : -b ≤ -a := by linarith [hx_le e1m (by simp [D]), h1, h3]
      refine ⟨fun v ↦ if v.1 = dmp then (-a + b) / (2 * r) else (-a - b) / (2 * r),
        fun v ↦ by dsimp only; split_ifs <;> exact div_nonneg (by linarith) (by positivity), ?_⟩
      have hVeq : V e0m = {dmp, dmm} := by simp [V, h01.symm]
      have hsum : (∑ v : V e0m, (if v.1 = dmp then (-a + b) / (2 * r) else (-a - b) / (2 * r)) •
          v.1.val) = ((-a + b) / (2 * r)) • dmp.val + ((-a - b) / (2 * r)) • dmm.val := by
        rw [Finset.sum_coe_sort (V e0m)
          (fun u ↦ (if u = dmp then (-a + b) / (2 * r) else (-a - b) / (2 * r)) • u.val),
          hVeq, Finset.sum_pair hdmp_dmm]
        simp [hdmp_dmm.symm]
      rw [hsum]; ext i; fin_cases i
      · change a = ((-a + b) / (2 * r)) * dmp.val.ofLp 0 + ((-a - b) / (2 * r)) * dmm.val.ofLp 0
        rw [mkSphere2_zero, mkSphere2_zero]; field_simp [hr_pos.ne']; ring
      · change b = ((-a + b) / (2 * r)) * dmp.val.ofLp 1 + ((-a - b) / (2 * r)) * dmm.val.ofLp 1
        rw [mkSphere2_one, mkSphere2_one]; field_simp [hr_pos.ne']; ring
    · have hab1 : a ≤ b := by linarith [hx_le e0p (by simp [D]), h2, h0]
      have hab2 : -a ≤ b := by linarith [hx_le e0m (by simp [D]), h2, h1]
      refine ⟨fun v ↦ if v.1 = dpp then (b + a) / (2 * r) else (b - a) / (2 * r),
        fun v ↦ by dsimp only; split_ifs <;> exact div_nonneg (by linarith) (by positivity), ?_⟩
      have hVeq : V e1p = {dpp, dmp} := by simp [V, h02.symm, h12.symm]
      have hsum : (∑ v : V e1p, (if v.1 = dpp then (b + a) / (2 * r) else (b - a) / (2 * r)) •
          v.1.val) = ((b + a) / (2 * r)) • dpp.val + ((b - a) / (2 * r)) • dmp.val := by
        rw [Finset.sum_coe_sort (V e1p)
          (fun u ↦ (if u = dpp then (b + a) / (2 * r) else (b - a) / (2 * r)) • u.val),
          hVeq, Finset.sum_pair hdpp_dmp]
        simp [hdpp_dmp.symm]
      rw [hsum]; ext i; fin_cases i
      · change a = ((b + a) / (2 * r)) * dpp.val.ofLp 0 + ((b - a) / (2 * r)) * dmp.val.ofLp 0
        rw [mkSphere2_zero, mkSphere2_zero]; field_simp [hr_pos.ne']; ring
      · change b = ((b + a) / (2 * r)) * dpp.val.ofLp 1 + ((b - a) / (2 * r)) * dmp.val.ofLp 1
        rw [mkSphere2_one, mkSphere2_one]; field_simp [hr_pos.ne']; ring
    · have hab1 : a ≤ -b := by linarith [hx_le e0p (by simp [D]), h3, h0]
      have hab2 : -a ≤ -b := by linarith [hx_le e0m (by simp [D]), h3, h1]
      refine ⟨fun v ↦ if v.1 = dpm then (-b + a) / (2 * r) else (-b - a) / (2 * r),
        fun v ↦ by dsimp only; split_ifs <;> exact div_nonneg (by linarith) (by positivity), ?_⟩
      have hVeq : V e1m = {dpm, dmm} := by simp [V, h03.symm, h13.symm, h23.symm]
      have hsum : (∑ v : V e1m, (if v.1 = dpm then (-b + a) / (2 * r) else (-b - a) / (2 * r)) •
          v.1.val) = ((-b + a) / (2 * r)) • dpm.val + ((-b - a) / (2 * r)) • dmm.val := by
        rw [Finset.sum_coe_sort (V e1m)
          (fun u ↦ (if u = dpm then (-b + a) / (2 * r) else (-b - a) / (2 * r)) • u.val),
          hVeq, Finset.sum_pair hdpm_dmm]
        simp [hdpm_dmm.symm]
      rw [hsum]; ext i; fin_cases i
      · change a = ((-b + a) / (2 * r)) * dpm.val.ofLp 0 + ((-b - a) / (2 * r)) * dmm.val.ofLp 0
        rw [mkSphere2_zero, mkSphere2_zero]; field_simp [hr_pos.ne']; ring
      · change b = ((-b + a) / (2 * r)) * dpm.val.ofLp 1 + ((-b - a) / (2 * r)) * dmm.val.ofLp 1
        rw [mkSphere2_one, mkSphere2_one]; field_simp [hr_pos.ne']; ring
  have : Nonempty (OrthodromicSphere (EuclideanSpace ℝ (Fin 2))) := ⟨e0p⟩
  have hsup := voronoi_sup_eq_vertexEstimate_sphere D hDne h0mem V hVne
    (fun δ hδ v hv ↦ (hVsub_and_dist δ hδ v hv).1) hcone
  have hval : voronoiVertexEstimate D hDne V hVne = Real.pi / 4 := by
    refine le_antisymm ?_ ?_
    · exact voronoiVertexEstimate_le fun δ hδ v hv ↦ (hVsub_and_dist δ hδ v hv).2.le
    · have hdpp_mem : dpp ∈ V e0p := by simp [V]
      have hdist := (hVsub_and_dist e0p (by simp [D]) dpp hdpp_mem).2
      exact hdist.symm.le.trans
        (le_voronoiVertexEstimate D hDne V hVne (by simp [D]) hdpp_mem)
  exact ⟨D, hDne, V, hVne, hDcard, h0mem, fun δ hδ v hv ↦ (hVsub_and_dist δ hδ v hv).1, hsup, hval⟩

/-! ### Counterexample: full-rank open-hemisphere sample set on `S²` (Eq. (14)) -/

/-- A point `v ∈ S` is a proper spherical Voronoi vertex of a sample set `D` if it lies in the
Voronoi regions of at least three pairwise distinct sample points in `D`. -/
def IsProperSphericalVoronoiVertex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Finset (OrthodromicSphere E)) (v : OrthodromicSphere E) : Prop :=
  ∃ δ₁ ∈ D, ∃ δ₂ ∈ D, ∃ δ₃ ∈ D,
    δ₁ ≠ δ₂ ∧ δ₁ ≠ δ₃ ∧ δ₂ ≠ δ₃ ∧
    v ∈ voronoiRegion D δ₁ ∧ v ∈ voronoiRegion D δ₂ ∧ v ∈ voronoiRegion D δ₃

/-- Counterexample (Section 4, Eq. (14), line 248): on the unit sphere `S²` with
orthodromic distance, full sample rank (`span ℝ D = ℝ³`) alone does NOT guarantee
`sup_{x ∈ S²} inf_{y ∈ D} d(x, y) = max_{v proper vertex} inf_{y ∈ D} d(v, y)`.
The 4-point open-hemisphere set `{(±3/5, 0, 4/5), (0, ±5/13, 12/13)}` spans `ℝ³` and has proper
Voronoi vertices, yet every proper Voronoi vertex satisfies `infDist v D ≤ arccos (-20 / √689)`,
strictly smaller than `infDist (0, 0, -1) D = arccos (-4 / 5) ≤ sup_x infDist x D`. -/
theorem sphericalVoronoi_openHemisphere_counterexample :
    ∃ D : Finset (OrthodromicSphere (EuclideanSpace ℝ (Fin 3))),
      D.card = 4 ∧
      Submodule.span ℝ
        (OrthodromicSphere.val '' (D : Set (OrthodromicSphere (EuclideanSpace ℝ (Fin 3))))) = ⊤ ∧
      (∃ v, IsProperSphericalVoronoiVertex D v) ∧
      ∃ s : OrthodromicSphere (EuclideanSpace ℝ (Fin 3)),
        ∀ v, IsProperSphericalVoronoiVertex D v →
          Metric.infDist v (D : Set (OrthodromicSphere (EuclideanSpace ℝ (Fin 3)))) <
            Metric.infDist s (D : Set (OrthodromicSphere (EuclideanSpace ℝ (Fin 3)))) := by
  classical
  let δ₀ := mkSphere3 (3 / 5) 0 (4 / 5) (by norm_num)
  let δ₁ := mkSphere3 (-3 / 5) 0 (4 / 5) (by norm_num)
  let δ₂ := mkSphere3 0 (5 / 13) (12 / 13) (by norm_num)
  let δ₃ := mkSphere3 0 (-5 / 13) (12 / 13) (by norm_num)
  let D : Finset (OrthodromicSphere (EuclideanSpace ℝ (Fin 3))) := {δ₀, δ₁, δ₂, δ₃}
  have h01 : δ₀ ≠ δ₁ := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 0) h
    rw [mkSphere3_zero, mkSphere3_zero] at this; norm_num at this
  have h02 : δ₀ ≠ δ₂ := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 0) h
    rw [mkSphere3_zero, mkSphere3_zero] at this; norm_num at this
  have h03 : δ₀ ≠ δ₃ := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 0) h
    rw [mkSphere3_zero, mkSphere3_zero] at this; norm_num at this
  have h12 : δ₁ ≠ δ₂ := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 0) h
    rw [mkSphere3_zero, mkSphere3_zero] at this; norm_num at this
  have h13 : δ₁ ≠ δ₃ := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 0) h
    rw [mkSphere3_zero, mkSphere3_zero] at this; norm_num at this
  have h23 : δ₂ ≠ δ₃ := by
    intro h; have := congrArg (fun p : OrthodromicSphere _ ↦ p.val.ofLp 1) h
    rw [mkSphere3_one, mkSphere3_one] at this; norm_num at this
  have hcard : D.card = 4 := by simp [D, h01, h02, h03, h12, h13, h23]
  have hDne : D.Nonempty := ⟨δ₀, by simp [D]⟩
  have hspan : Submodule.span ℝ
      (OrthodromicSphere.val '' (D : Set (OrthodromicSphere (EuclideanSpace ℝ (Fin 3))))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h0m : δ₀.val ∈ Submodule.span ℝ (OrthodromicSphere.val '' (D : Set _)) :=
      Submodule.subset_span ⟨δ₀, by simp [D], rfl⟩
    have h1m : δ₁.val ∈ Submodule.span ℝ (OrthodromicSphere.val '' (D : Set _)) :=
      Submodule.subset_span ⟨δ₁, by simp [D], rfl⟩
    have h2m : δ₂.val ∈ Submodule.span ℝ (OrthodromicSphere.val '' (D : Set _)) :=
      Submodule.subset_span ⟨δ₂, by simp [D], rfl⟩
    have h3m : δ₃.val ∈ Submodule.span ℝ (OrthodromicSphere.val '' (D : Set _)) :=
      Submodule.subset_span ⟨δ₃, by simp [D], rfl⟩
    have hx_eq : x =
        ((5 * x.ofLp 0 / 6) • (δ₀.val - δ₁.val)) +
        ((13 * x.ofLp 1 / 10) • (δ₂.val - δ₃.val)) +
        ((5 * x.ofLp 2 / 8) • (δ₀.val + δ₁.val)) := by
      ext i
      fin_cases i
      · change x.ofLp 0 =
          (5 * x.ofLp 0 / 6) * (δ₀.val.ofLp 0 - δ₁.val.ofLp 0) +
          (13 * x.ofLp 1 / 10) * (δ₂.val.ofLp 0 - δ₃.val.ofLp 0) +
          (5 * x.ofLp 2 / 8) * (δ₀.val.ofLp 0 + δ₁.val.ofLp 0)
        rw [mkSphere3_zero, mkSphere3_zero, mkSphere3_zero, mkSphere3_zero]; ring
      · change x.ofLp 1 =
          (5 * x.ofLp 0 / 6) * (δ₀.val.ofLp 1 - δ₁.val.ofLp 1) +
          (13 * x.ofLp 1 / 10) * (δ₂.val.ofLp 1 - δ₃.val.ofLp 1) +
          (5 * x.ofLp 2 / 8) * (δ₀.val.ofLp 1 + δ₁.val.ofLp 1)
        rw [mkSphere3_one, mkSphere3_one, mkSphere3_one, mkSphere3_one]; ring
      · change x.ofLp 2 =
          (5 * x.ofLp 0 / 6) * (δ₀.val.ofLp 2 - δ₁.val.ofLp 2) +
          (13 * x.ofLp 1 / 10) * (δ₂.val.ofLp 2 - δ₃.val.ofLp 2) +
          (5 * x.ofLp 2 / 8) * (δ₀.val.ofLp 2 + δ₁.val.ofLp 2)
        rw [mkSphere3_two, mkSphere3_two, mkSphere3_two, mkSphere3_two]; ring
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ h0m h1m))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ h2m h3m)))
      (Submodule.smul_mem _ _ (Submodule.add_mem _ h0m h1m))
  have h689 : (0 : ℝ) < Real.sqrt 689 := Real.sqrt_pos.mpr (by norm_num)
  have h689_sq : Real.sqrt 689 ^ 2 = 689 := Real.sq_sqrt (by norm_num)
  let vA := mkSphere3 0 (8 / Real.sqrt 689) (-25 / Real.sqrt 689) (by
    rw [div_pow, div_pow, h689_sq]; norm_num)
  have hvA_prop : IsProperSphericalVoronoiVertex D vA := by
    have h0 : inner ℝ vA.val δ₀.val = -20 / Real.sqrt 689 := by
      rw [inner_mkSphere3, mkSphere3_zero, mkSphere3_one, mkSphere3_two]; ring
    have h1 : inner ℝ vA.val δ₁.val = -20 / Real.sqrt 689 := by
      rw [inner_mkSphere3, mkSphere3_zero, mkSphere3_one, mkSphere3_two]; ring
    have h2 : inner ℝ vA.val δ₂.val = -20 / Real.sqrt 689 := by
      rw [inner_mkSphere3, mkSphere3_zero, mkSphere3_one, mkSphere3_two]; ring
    have h3 : inner ℝ vA.val δ₃.val = -340 / (13 * Real.sqrt 689) := by
      rw [inner_mkSphere3, mkSphere3_zero, mkSphere3_one, mkSphere3_two]; ring
    have h3_le : inner ℝ vA.val δ₃.val ≤ -20 / Real.sqrt 689 := by
      rw [h3]
      have : -340 / (13 * Real.sqrt 689) - -20 / Real.sqrt 689 = -80 / (13 * Real.sqrt 689) := by
        field_simp; ring
      have hneg : -80 / (13 * Real.sqrt 689) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      linarith
    have hvA_reg : ∀ δ ∈ ({δ₀, δ₁, δ₂} : Finset _), vA ∈ voronoiRegion D δ := by
      intro δ hδ δ' hδ'
      rw [inner_ge_iff_dist_le]
      have hδ_val : inner ℝ vA.val δ.val = -20 / Real.sqrt 689 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
        rcases hδ with rfl | rfl | rfl <;> assumption
      rw [hδ_val]
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hδ'
      rcases hδ' with rfl | rfl | rfl | rfl
      · exact h0.le
      · exact h1.le
      · exact h2.le
      · exact h3_le
    exact ⟨δ₀, by simp [D], δ₁, by simp [D], δ₂, by simp [D], h01, h02, h12,
      hvA_reg δ₀ (by simp), hvA_reg δ₁ (by simp), hvA_reg δ₂ (by simp)⟩
  let s := mkSphere3 0 0 (-1) (by norm_num)
  have hs_inf : Metric.infDist s (D : Set _) = Real.arccos (-4 / 5) := by
    have hs0 : inner ℝ s.val δ₀.val = -4 / 5 := by
      rw [inner_mkSphere3, mkSphere3_zero, mkSphere3_one, mkSphere3_two]; ring
    have hs1 : inner ℝ s.val δ₁.val = -4 / 5 := by
      rw [inner_mkSphere3, mkSphere3_zero, mkSphere3_one, mkSphere3_two]; ring
    have hs2 : inner ℝ s.val δ₂.val = -12 / 13 := by
      rw [inner_mkSphere3, mkSphere3_zero, mkSphere3_one, mkSphere3_two]; ring
    have hs3 : inner ℝ s.val δ₃.val = -12 / 13 := by
      rw [inner_mkSphere3, mkSphere3_zero, mkSphere3_one, mkSphere3_two]; ring
    have hsR : s ∈ voronoiRegion D δ₀ := by
      intro δ' hδ'
      rw [inner_ge_iff_dist_le, hs0]
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hδ'
      rcases hδ' with rfl | rfl | rfl | rfl <;> linarith
    rw [← (mem_voronoiRegion_iff_eq_infDist hDne (by simp [D]) s).mp hsR,
      OrthodromicSphere.dist_eq_arccos, hs0]
  have hbound_acos : Real.arccos (-20 / Real.sqrt 689) < Real.arccos (-4 / 5) := by
    have hgt : (20 : ℝ) / Real.sqrt 689 < 4 / 5 := by
      rw [div_lt_div_iff₀ h689 (by norm_num : (0 : ℝ) < 5)]
      have hsq : (20 * 5 : ℝ) ^ 2 < (4 * Real.sqrt 689) ^ 2 := by
        rw [mul_pow, mul_pow, h689_sq]; norm_num
      nlinarith only [hsq, h689]
    have hpos : (0 : ℝ) < 20 / Real.sqrt 689 := by positivity
    refine Real.arccos_lt_arccos (by norm_num) ?_ ?_
    · rw [neg_div, neg_div]; linarith only [hgt]
    · rw [neg_div]; linarith only [hpos]
  refine ⟨D, hcard, hspan, ⟨vA, hvA_prop⟩, s, fun v hv ↦ ?_⟩
  rw [hs_inf]
  rcases hv with ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hva, hvb, hvc⟩
  have hv_sq : v.val.ofLp 0 ^ 2 + v.val.ofLp 1 ^ 2 + v.val.ofLp 2 ^ 2 = 1 := by
    have hsq : ‖v.val‖ ^ 2 = 1 := by rw [v.norm_eq_one]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  have h_eq_inf : ∀ δ ∈ D, v ∈ voronoiRegion D δ →
      Metric.infDist v (D : Set _) = Real.arccos (inner ℝ v.val δ.val) := by
    intro δ hδ hvδ
    rw [← (mem_voronoiRegion_iff_eq_infDist hDne hδ v).mp hvδ, OrthodromicSphere.dist_eq_arccos]
  have h_le_all : ∀ δ ∈ D, v ∈ voronoiRegion D δ →
      ∀ δ' ∈ D, inner ℝ v.val δ'.val ≤ inner ℝ v.val δ.val := by
    intro δ _ hvδ δ' hδ'
    exact (inner_ge_iff_dist_le v δ δ').mp (hvδ δ' hδ')
  have hinner_ge : -20 / Real.sqrt 689 ≤ inner ℝ v.val a.val := by
    have hv_eq : inner ℝ v.val b.val = inner ℝ v.val a.val ∧
        inner ℝ v.val c.val = inner ℝ v.val a.val :=
      ⟨le_antisymm (h_le_all a ha hva b hb) (h_le_all b hb hvb a ha),
        le_antisymm (h_le_all a ha hva c hc) (h_le_all c hc hvc a ha)⟩
    have htriple : ({a, b, c} : Finset _) ⊆ D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a, b, c} : Finset _).card = 3 := by simp [hab, hac, hbc]
    have hnot_all : ∃ d ∈ D, d ∉ ({a, b, c} : Finset _) := by
      by_contra hall
      push Not at hall
      have hle := Finset.card_le_card (hall : D ⊆ {a, b, c})
      omega
    rcases hnot_all with ⟨d, hdD, hdnot⟩
    have hmem_other : ∀ δ ∈ D, δ ≠ d → δ ∈ ({a, b, c} : Finset _) := by
      intro δ hδ hδd
      have hsub2 : ({a, b, c} : Finset _) ⊆ D.erase d := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxd ↦ hdnot (hxd ▸ hx), htriple hx⟩
      have hcard_er : (D.erase d).card = 3 := by rw [Finset.card_erase_of_mem hdD, hcard]
      exact (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm.subset
        (Finset.mem_erase.mpr ⟨hδd, hδ⟩)
    have h_eq_of_ne : ∀ δ ∈ D, δ ≠ d → inner ℝ v.val δ.val = inner ℝ v.val a.val := by
      intro δ hδ hδd
      have hmem := hmem_other δ hδ hδd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · rfl
      · exact hv_eq.1
      · exact hv_eq.2
    have h_le_d : inner ℝ v.val d.val ≤ inner ℝ v.val a.val := h_le_all a ha hva d hdD
    set x0 := v.val.ofLp 0
    set x1 := v.val.ofLp 1
    set x2 := v.val.ofLp 2
    have hi0 : inner ℝ v.val δ₀.val = (3 / 5) * x0 + (4 / 5) * x2 := by
      rw [inner_mkSphere3]; ring
    have hi1 : inner ℝ v.val δ₁.val = -(3 / 5) * x0 + (4 / 5) * x2 := by
      rw [inner_mkSphere3]; ring
    have hi2 : inner ℝ v.val δ₂.val = (5 / 13) * x1 + (12 / 13) * x2 := by
      rw [inner_mkSphere3]; ring
    have hi3 : inner ℝ v.val δ₃.val = -(5 / 13) * x1 + (12 / 13) * x2 := by
      rw [inner_mkSphere3]; ring
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hdD
    rcases hdD with rfl | rfl | rfl | rfl
    · have e1 := h_eq_of_ne δ₁ (by simp [D]) h01.symm
      have e2 := h_eq_of_ne δ₂ (by simp [D]) h02.symm
      have e3 := h_eq_of_ne δ₃ (by simp [D]) h03.symm
      have hx1 : x1 = 0 := by linarith [e2, e3, hi2, hi3]
      have hx0 : 39 * x0 = -8 * x2 := by linarith [e1, e2, hi1, hi2, hx1]
      have hx0_le : x0 ≤ 0 := by linarith [h_le_d, e1, hi0, hi1]
      have hx2_nn : 0 ≤ x2 := by linarith [hx0, hx0_le]
      have ha_nn : 0 ≤ inner ℝ v.val a.val := by linarith [e2, hi2, hx1, hx2_nn]
      have hneg_l : -20 / Real.sqrt 689 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) h689.le
      linarith
    · have e0 := h_eq_of_ne δ₀ (by simp [D]) h01
      have e2 := h_eq_of_ne δ₂ (by simp [D]) h12.symm
      have e3 := h_eq_of_ne δ₃ (by simp [D]) h13.symm
      have hx1 : x1 = 0 := by linarith [e2, e3, hi2, hi3]
      have hx0 : 39 * x0 = 8 * x2 := by linarith [e0, e2, hi0, hi2, hx1]
      have hx0_nn : 0 ≤ x0 := by linarith [h_le_d, e0, hi0, hi1]
      have hx2_nn : 0 ≤ x2 := by linarith [hx0, hx0_nn]
      have ha_nn : 0 ≤ inner ℝ v.val a.val := by linarith [e2, hi2, hx1, hx2_nn]
      have hneg_l : -20 / Real.sqrt 689 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) h689.le
      linarith
    · have e0 := h_eq_of_ne δ₀ (by simp [D]) h02
      have e1 := h_eq_of_ne δ₁ (by simp [D]) h12
      have e3 := h_eq_of_ne δ₃ (by simp [D]) h23.symm
      have hx0 : x0 = 0 := by linarith [e0, e1, hi0, hi1]
      have hx1 : 25 * x1 = 8 * x2 := by linarith [e0, e3, hi0, hi3, hx0]
      have hx1_le : x1 ≤ 0 := by linarith [h_le_d, e3, hi2, hi3]
      have hx2_le : x2 ≤ 0 := by linarith [hx1, hx1_le]
      have hx2_sq : 689 * x2 ^ 2 = 625 := by
        have h1 : x1 = (8 / 25) * x2 := by linarith only [hx1]
        have hv' := hv_sq
        rw [hx0, h1] at hv'
        linarith only [hv']
      have hx2_eq : x2 = -25 / Real.sqrt 689 := by
        have hsq2 : x2 ^ 2 = (-25 / Real.sqrt 689) ^ 2 := by
          rw [div_pow, h689_sq]; linarith only [hx2_sq]
        have hneg2 : -25 / Real.sqrt 689 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num) h689.le
        nlinarith only [hsq2, hx2_le, hneg2]
      have ha_eq : inner ℝ v.val a.val = -20 / Real.sqrt 689 := by
        rw [← e0, hi0, hx0, hx2_eq]; ring
      exact ha_eq.ge
    · have e0 := h_eq_of_ne δ₀ (by simp [D]) h03
      have e1 := h_eq_of_ne δ₁ (by simp [D]) h13
      have e2 := h_eq_of_ne δ₂ (by simp [D]) h23
      have hx0 : x0 = 0 := by linarith only [e0, e1, hi0, hi1]
      have hx1 : 25 * x1 = -8 * x2 := by linarith only [e0, e2, hi0, hi2, hx0]
      have hx1_nn : 0 ≤ x1 := by linarith only [h_le_d, e2, hi2, hi3]
      have hx2_le : x2 ≤ 0 := by linarith only [hx1, hx1_nn]
      have hx2_sq : 689 * x2 ^ 2 = 625 := by
        have h1 : x1 = -(8 / 25) * x2 := by linarith only [hx1]
        have hv' := hv_sq
        rw [hx0, h1] at hv'
        linarith only [hv']
      have hx2_eq : x2 = -25 / Real.sqrt 689 := by
        have hsq2 : x2 ^ 2 = (-25 / Real.sqrt 689) ^ 2 := by
          rw [div_pow, h689_sq]; linarith only [hx2_sq]
        have hneg2 : -25 / Real.sqrt 689 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num) h689.le
        nlinarith only [hsq2, hx2_le, hneg2]
      have ha_eq : inner ℝ v.val a.val = -20 / Real.sqrt 689 := by
        rw [← e0, hi0, hx0, hx2_eq]; ring
      exact ha_eq.ge
  rw [h_eq_inf a ha hva]
  exact (Real.arccos_le_arccos hinner_ge).trans_lt hbound_acos

end Papers.arxiv_2107_07378
