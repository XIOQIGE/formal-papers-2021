module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Logan S. Fox, "Geodesic bicombings on some
   hyperspaces", arXiv:2106.12681v2, https://arxiv.org/abs/2106.12681. Original paper copyright
   (c) 2021-2022 Logan S. Fox, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.HopfRinow
public import Papers.arxiv_2106_12681.Hyperspace

import Mathlib.Topology.MetricSpace.Completion
import TauCeti.Topology.MetricSpace.Length.Lipschitz

/-!
# Geodesic Bicombings on Compact Hyperspaces and Sosov's Length-Space Theorem

This module formalizes Section 5 of Logan S. Fox, *Geodesic bicombings on some hyperspaces*
(`arXiv:2106.12681v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_12681.metricProj`, `Papers.arxiv_2106_12681.geodesicSlice`,
  `Papers.arxiv_2106_12681.compactBicombingHalf`,
  `Papers.arxiv_2106_12681.compactBicombingSet`: metric projection $P_A(x)$, geodesic slice
  $\omega(a, b, t)$, and the compact-hyperspace bicombing set $\Sigma(A, B, t)$.
- `Papers.arxiv_2106_12681.isCompact_compactBicombingSet`,
  `Papers.arxiv_2106_12681.compactHyperspaceBicombing`,
  `Papers.arxiv_2106_12681.compactHyperspaceBicombingOfGeodesic`,
  `Papers.arxiv_2106_12681.isReversible_compactHyperspaceBicombing`: compactness of
  $\Sigma(A, B, t)$ and construction of the reversible geodesic bicombing on $(K(X), d_H)$ for
  proper metric spaces admitting a geodesic bicombing.
- `Papers.arxiv_2106_12681.isLengthSpace_closedBoundeds_of_isLengthSpace`,
  `Papers.arxiv_2106_12681.isLengthSpace_closedBoundeds_iff_exists_isApproxMidpoint`,
  `Papers.arxiv_2106_12681.isLengthSpace_closedBoundeds_iff`,
  `Papers.arxiv_2106_12681.PuncturedReal`,
  `Papers.arxiv_2106_12681.not_isLengthSpace_puncturedReal`,
  `Papers.arxiv_2106_12681.isLengthSpace_closedBoundeds_puncturedReal`: Sosov's theorem on the
  closed-bounded hyperspace $(B(X), d_H)$, its exact approximate-midpoint characterization on
  arbitrary metric spaces, and the incomplete counterexample $X = \mathbb{R} \setminus \{0\}$.
- `Papers.arxiv_2106_12681.isGeodesicSpace_nonemptyCompacts_iff`: equivalence between
  geodesicity of $(K(X), d_H)$ and geodesicity of $(X, d)$ for proper metric spaces.
- `Papers.arxiv_2106_12681.not_isMetricMidpoint_exampleMidJoinCompact`,
  `Papers.arxiv_2106_12681.not_isMetricMidpoint_exampleMidJoinHullCompact`,
  `Papers.arxiv_2106_12681.not_isConical_compactHyperspaceBicombing_unitInterval`: explicit
  computations on $[0, 1]$ showing failure of the naive pairwise-midpoint formula and
  non-conicality of the compact-hyperspace bicombing.

## Source correspondence

- Section 5 (`\label{sec: bicombing k(x)}`, `BicombingHyperspace.tex`, lines 491–605):
  - Theorem 5.1 (Sosov, lines 498–500): `isLengthSpace_closedBoundeds_of_isLengthSpace`,
    `isLengthSpace_closedBoundeds_iff_exists_isApproxMidpoint`, `isLengthSpace_closedBoundeds_iff`,
    `PuncturedReal`, `not_isLengthSpace_puncturedReal`,
    `isLengthSpace_closedBoundeds_puncturedReal`.
  - Corollary 5.2 (`\label{cor: hausdorff geodesic}`, lines 504–506):
    `isGeodesicSpace_nonemptyCompacts_iff`.
  - Example 5.3 (`\label{ex: failed bicombing}`, lines 512–519): `exampleSetA`, `exampleSetB`,
    `exampleMidJoinSet`, `exampleMidJoinCompact`,
    `iUnion_convexSubsetBicombing_half_eq_exampleMidJoinSet`, `dist_exampleSetA_exampleSetB`,
    `hausdorffDist_exampleSetA_exampleMidJoinSet`, `hausdorffDist_exampleSetB_exampleMidJoinSet`,
    `not_isMetricMidpoint_exampleMidJoinCompact`, `closedConvexHull_exampleMidJoinSet_eq`,
    `hausdorffDist_exampleSetA_exampleMidJoinHullSet`,
    `not_isMetricMidpoint_exampleMidJoinHullCompact`.
  - Proposition 5.4 (`\label{prop: compact set bicombing}`, lines 521–580): `metricProj`,
    `geodesicSlice`, `compactBicombingHalf`, `compactBicombingSet`,
    `isCompact_compactBicombingSet`, `nonempty_compactBicombingSet`,
    `exists_mem_geodesicSlice_dist_eq`, `compactHyperspaceBicombing`,
    `isReversible_compactHyperspaceBicombing`, `compactHyperspaceBicombingOfGeodesic`.
  - Example 5.5 (`\label{ex: not conical}`, lines 590–598): `exampleSetC`,
    `coe_compactHyperspaceBicombing_exampleSetA_exampleSetB_half`,
    `coe_compactHyperspaceBicombing_exampleSetA_exampleSetC_half`,
    `dist_compactHyperspaceBicombing_exampleSetA_half`, `dist_exampleSetB_exampleSetC`,
    `half_dist_exampleSetB_exampleSetC_lt`,
    `not_isConical_compactHyperspaceBicombing_unitInterval`.

## Formalization notes

Under the standard Bridson–Haefliger path-length definition of an intrinsic metric
(`TauCeti.IsLengthSpace`, as referenced in Footnote 2 of `arXiv:2106.12681v2`), the forward
implication $(X, d) \implies (B(X), d_H)$ of Sosov's theorem holds unconditionally for every
metric space $X$ (`isLengthSpace_closedBoundeds_of_isLengthSpace`), whereas the converse
$(B(X), d_H) \implies (X, d)$ requires completeness (`[CompleteSpace X]`, proved in
`isLengthSpace_closedBoundeds_iff`). On the incomplete punctured real line
$X = \{x : \mathbb{R} // x \ne 0\}$, $(B(X), d_H)$ is a length space
(`isLengthSpace_closedBoundeds_puncturedReal`) while $(X, d)$ is disconnected and not a length
space (`not_isLengthSpace_puncturedReal`). Without completeness, $(B(X), d_H)$ being a length
space is equivalent to approximate-midpoint convexity of $X$
(`isLengthSpace_closedBoundeds_iff_exists_isApproxMidpoint`).
-/

public section
noncomputable section

open Bornology Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_12681

/-! ### Metric Projection $P_A(x)$ and Geodesic Slice $\omega(a, b, t)$ -/

section MetricProjAndSlice

variable {X : Type*} [MetricSpace X]

/-- The *metric projection* $P_A(x) = \{a \in A : d(x, a) = d(x, A)\}$ of $x$ onto $A$. -/
def metricProj (A : Set X) (x : X) : Set X :=
  {a ∈ A | dist x a = Metric.infDist x A}

theorem metricProj_def (A : Set X) (x : X) :
    metricProj A x = {a ∈ A | dist x a = Metric.infDist x A} := by rfl

@[simp, grind =] theorem mem_metricProj_iff {A : Set X} {x a : X} :
    a ∈ metricProj A x ↔ a ∈ A ∧ dist x a = Metric.infDist x A := by rfl

theorem metricProj_subset (A : Set X) (x : X) : metricProj A x ⊆ A := fun _ h ↦ h.1

/-- For any nonempty compact set $A \subseteq X$, the metric projection $P_A(x)$ is nonempty for
every $x \in X$. -/
theorem IsCompact.metricProj_nonempty {A : Set X} (hA : IsCompact A) (hne : A.Nonempty) (x : X) :
    (metricProj A x).Nonempty := by
  obtain ⟨a, ha, hdist⟩ := hA.exists_infDist_eq_dist hne x
  exact ⟨a, ha, hdist.symm⟩

/-- The *geodesic slice* $\omega(a, b, t) = \{x \in X : d(a, x) = t\,d(a, b) \text{ and }
d(x, b) = (1 - t)\,d(a, b)\}$ at ratio $t \in [0, 1]$ between $a$ and $b$. -/
def geodesicSlice (a b : X) (t : unitInterval) : Set X :=
  {x : X | dist a x = (t : ℝ) * dist a b ∧ dist x b = (1 - (t : ℝ)) * dist a b}

theorem geodesicSlice_def (a b : X) (t : unitInterval) :
    geodesicSlice a b t =
      {x : X | dist a x = (t : ℝ) * dist a b ∧ dist x b = (1 - (t : ℝ)) * dist a b} := by rfl

@[simp, grind =] theorem mem_geodesicSlice_iff {a b x : X} {t : unitInterval} :
    x ∈ geodesicSlice a b t ↔
      dist a x = (t : ℝ) * dist a b ∧ dist x b = (1 - (t : ℝ)) * dist a b := by rfl

/-- Alignment of `geodesicSlice` with `Metric.ratioSet`. -/
theorem geodesicSlice_eq_ratioSet (a b : X) (t : unitInterval) :
    geodesicSlice a b t = Metric.ratioSet (t : ℝ) a b := by
  ext x; rw [mem_geodesicSlice_iff, Metric.mem_ratioSet_iff]

@[simp, grind =] theorem geodesicSlice_zero (a b : X) : geodesicSlice a b 0 = {a} := by
  ext x
  simp only [mem_geodesicSlice_iff, Icc.coe_zero, zero_mul, sub_zero, one_mul, dist_eq_zero,
    mem_singleton_iff]
  exact ⟨fun ⟨h, _⟩ ↦ h.symm, fun h ↦ ⟨h.symm, by rw [h]⟩⟩

@[simp, grind =] theorem geodesicSlice_one (a b : X) : geodesicSlice a b 1 = {b} := by
  ext x
  simp only [mem_geodesicSlice_iff, Icc.coe_one, one_mul, sub_self, zero_mul, dist_eq_zero,
    mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rw [h], h⟩⟩

/-- Reversing endpoints and complementing $t \mapsto 1 - t$ preserves `geodesicSlice`. -/
theorem geodesicSlice_symm (a b : X) (t : unitInterval) :
    geodesicSlice b a (unitInterval.symm t) = geodesicSlice a b t := by
  ext x
  simp only [mem_geodesicSlice_iff, unitInterval.coe_symm_eq, sub_sub_cancel]
  rw [dist_comm b x, dist_comm x a, dist_comm b a]
  exact and_comm

/-- Every geodesic bicombing evaluates into `geodesicSlice`. -/
theorem GeodesicBicombing.apply_mem_geodesicSlice (σ : GeodesicBicombing X) (a b : X)
    (t : unitInterval) : σ a b t ∈ geodesicSlice a b t :=
  ⟨σ.dist_left_apply a b t, σ.dist_apply_right a b t⟩

/-- Whenever $X$ admits a geodesic bicombing, `geodesicSlice a b t` is nonempty. -/
theorem geodesicSlice_nonempty (hσ : Nonempty (GeodesicBicombing X)) (a b : X)
    (t : unitInterval) : (geodesicSlice a b t).Nonempty :=
  let ⟨σ⟩ := hσ; ⟨σ a b t, σ.apply_mem_geodesicSlice a b t⟩

/-- Concatenation through a geodesic slice point: if $X$ admits a geodesic bicombing and
$z \in \omega(a, u, s)$, then for every $t \in [0, 1]$ there exists $z_t \in \omega(a, u, t)$
with $d(z, z_t) = |t - s|\,d(a, u)$. -/
theorem exists_mem_geodesicSlice_dist_eq (hσ : Nonempty (GeodesicBicombing X))
    {a u z : X} {s : unitInterval} (hz : z ∈ geodesicSlice a u s) (t : unitInterval) :
    ∃ z_t ∈ geodesicSlice a u t, dist z z_t = |(t : ℝ) - (s : ℝ)| * dist a u := by
  obtain ⟨σ⟩ := hσ
  rcases eq_or_lt_of_le s.2.1 with hs0 | hs0
  · obtain rfl : s = 0 := Subtype.ext hs0.symm
    obtain rfl : z = a := by simpa using hz
    exact ⟨σ z u t, σ.apply_mem_geodesicSlice z u t,
      by simpa [abs_of_nonneg t.2.1] using σ.dist_left_apply z u t⟩
  · rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
    · obtain rfl : s = 1 := Subtype.ext hs1
      obtain rfl : z = u := by simpa using hz
      refine ⟨σ a z t, σ.apply_mem_geodesicSlice a z t, ?_⟩
      rw [dist_comm, σ.dist_apply_right, Icc.coe_one, abs_sub_comm,
        abs_of_nonneg (unitInterval.one_sub_nonneg t)]
    · rw [mem_geodesicSlice_iff] at hz
      have h1s : 0 < 1 - (s : ℝ) := sub_pos.2 hs1
      by_cases hts : (t : ℝ) ≤ (s : ℝ)
      · let q : unitInterval := ⟨(t : ℝ) / (s : ℝ), div_nonneg t.2.1 hs0.le, (div_le_one hs0).2 hts⟩
        have h_az : dist a (σ a z q) = (t : ℝ) * dist a u := by
          rw [σ.dist_left_apply, hz.1]
          change ((t : ℝ) / (s : ℝ)) * ((s : ℝ) * dist a u) = _; field_simp [hs0.ne']
        have h_zz : dist (σ a z q) z = ((s : ℝ) - (t : ℝ)) * dist a u := by
          rw [σ.dist_apply_right, hz.1]
          change (1 - (t : ℝ) / (s : ℝ)) * ((s : ℝ) * dist a u) = _; field_simp [hs0.ne']
        have h_zu : dist (σ a z q) u = (1 - (t : ℝ)) * dist a u := by
          linarith [dist_triangle a (σ a z q) u, dist_triangle (σ a z q) z u, hz.2]
        refine ⟨σ a z q, ⟨h_az, h_zu⟩, ?_⟩
        rw [dist_comm, h_zz, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hts)]
      · push Not at hts
        let q : unitInterval := ⟨((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ)),
          div_nonneg (sub_nonneg.2 hts.le) h1s.le, (div_le_one h1s).2 (by linarith [t.2.2])⟩
        have h_zz : dist z (σ z u q) = ((t : ℝ) - (s : ℝ)) * dist a u := by
          rw [σ.dist_left_apply, hz.2]
          change (((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ))) * ((1 - (s : ℝ)) * dist a u) = _
          field_simp [h1s.ne']
        have h_zu : dist (σ z u q) u = (1 - (t : ℝ)) * dist a u := by
          rw [σ.dist_apply_right, hz.2]
          change (1 - ((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ))) * ((1 - (s : ℝ)) * dist a u) = _
          field_simp [h1s.ne']; ring
        have h_az : dist a (σ z u q) = (t : ℝ) * dist a u := by
          linarith [dist_triangle a (σ z u q) u, dist_triangle a z (σ z u q), hz.1]
        exact ⟨σ z u q, ⟨h_az, h_zu⟩, by rw [h_zz, abs_of_nonneg (sub_nonneg.2 hts.le)]⟩

end MetricProjAndSlice

/-! ### Compact-Hyperspace Geodesic Bicombing on $(K(X), d_H)$ -/

section CompactHyperspaceBicombing

variable {X : Type*} [MetricSpace X]

/-- Directed half $Z_t(A, B) = \bigcup_{a \in A} \bigcup_{u \in P_B(a)} \omega(a, u, t)$ of the
compact-hyperspace bicombing. -/
def compactBicombingHalf (A B : Set X) (t : unitInterval) : Set X :=
  ⋃ a ∈ A, ⋃ u ∈ metricProj B a, geodesicSlice a u t

theorem compactBicombingHalf_def (A B : Set X) (t : unitInterval) :
    compactBicombingHalf A B t = ⋃ a ∈ A, ⋃ u ∈ metricProj B a, geodesicSlice a u t := by rfl

@[simp, grind =] theorem mem_compactBicombingHalf_iff {A B : Set X} {t : unitInterval} {z : X} :
    z ∈ compactBicombingHalf A B t ↔
      ∃ a ∈ A, ∃ u ∈ metricProj B a, z ∈ geodesicSlice a u t := by
  simp only [compactBicombingHalf, mem_iUnion, exists_prop]

/-- The compact-hyperspace bicombing set
$\Sigma(A, B, t) = \bigl(\bigcup_{a \in A} \bigcup_{u \in P_B(a)} \omega(a, u, t)\bigr) \cup
\bigl(\bigcup_{b \in B} \bigcup_{v \in P_A(b)} \omega(v, b, t)\bigr)$. -/
def compactBicombingSet (A B : Set X) (t : unitInterval) : Set X :=
  (⋃ a ∈ A, ⋃ u ∈ metricProj B a, geodesicSlice a u t) ∪
    (⋃ b ∈ B, ⋃ v ∈ metricProj A b, geodesicSlice v b t)

theorem compactBicombingSet_def (A B : Set X) (t : unitInterval) :
    compactBicombingSet A B t =
      (⋃ a ∈ A, ⋃ u ∈ metricProj B a, geodesicSlice a u t) ∪
        (⋃ b ∈ B, ⋃ v ∈ metricProj A b, geodesicSlice v b t) := by rfl

theorem mem_compactBicombingSet_iff {A B : Set X} {t : unitInterval} {z : X} :
    z ∈ compactBicombingSet A B t ↔
      (∃ a ∈ A, ∃ u ∈ metricProj B a, z ∈ geodesicSlice a u t) ∨
        (∃ b ∈ B, ∃ v ∈ metricProj A b, z ∈ geodesicSlice v b t) := by
  simp only [compactBicombingSet, mem_union, mem_iUnion, exists_prop]

/-- Representation of `compactBicombingSet` as the union of `compactBicombingHalf` and its
reversed counterpart. -/
theorem compactBicombingSet_eq_union_half (A B : Set X) (t : unitInterval) :
    compactBicombingSet A B t =
      compactBicombingHalf A B t ∪ compactBicombingHalf B A (unitInterval.symm t) := by
  simp only [compactBicombingSet, compactBicombingHalf, geodesicSlice_symm]

/-- Reversibility symmetry $\Sigma(B, A, 1 - t) = \Sigma(A, B, t)$. -/
theorem compactBicombingSet_symm (A B : Set X) (t : unitInterval) :
    compactBicombingSet B A (unitInterval.symm t) = compactBicombingSet A B t := by
  rw [compactBicombingSet_eq_union_half, compactBicombingSet_eq_union_half,
    unitInterval.symm_symm, Set.union_comm]

/-- Sequential-compactness proof that `compactBicombingHalf A B t` is closed whenever $A$ and $B$
are compact. -/
theorem isClosed_compactBicombingHalf {A B : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (t : unitInterval) : IsClosed (compactBicombingHalf A B t) := by
  rw [← isSeqClosed_iff_isClosed]
  intro z x hz hzx
  choose a ha u hu hslice using fun n ↦ mem_compactBicombingHalf_iff.1 (hz n)
  obtain ⟨a₀, ha₀, φ, hφ, ha_lim⟩ := hA.tendsto_subseq ha
  obtain ⟨u₀, hu₀, ψ, hψ, hu_lim⟩ := hB.tendsto_subseq (fun k ↦ (hu (φ k)).1)
  let idx : ℕ → ℕ := φ ∘ ψ
  have hz_lim : Tendsto (z ∘ idx) atTop (𝓝 x) :=
    hzx.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have ha_lim' : Tendsto (a ∘ idx) atTop (𝓝 a₀) := ha_lim.comp hψ.tendsto_atTop
  have h_au : Tendsto (fun j ↦ dist (a (idx j)) (u (idx j))) atTop (𝓝 (dist a₀ u₀)) :=
    ha_lim'.dist hu_lim
  have hu_proj : u₀ ∈ metricProj B a₀ :=
    ⟨hu₀, tendsto_nhds_unique h_au
      ((((Metric.continuous_infDist_pt B).tendsto a₀).comp ha_lim').congr' <|
        Eventually.of_forall fun j ↦ ((hu (idx j)).2).symm)⟩
  have hx_slice : x ∈ geodesicSlice a₀ u₀ t :=
    ⟨tendsto_nhds_unique (ha_lim'.dist hz_lim)
      ((h_au.const_mul (t : ℝ)).congr' <| Eventually.of_forall fun j ↦ ((hslice (idx j)).1).symm),
     tendsto_nhds_unique (hz_lim.dist hu_lim)
      ((h_au.const_mul (1 - (t : ℝ))).congr' <|
        Eventually.of_forall fun j ↦ ((hslice (idx j)).2).symm)⟩
  exact mem_compactBicombingHalf_iff.2 ⟨a₀, ha₀, u₀, hu_proj, hx_slice⟩

/-- Pairwise distance bound $d(z, z') \le 2 t\,d_H(A, B) + \mathrm{diam}(A)$ on
`compactBicombingHalf A B t` for bounded sets $A, B$. -/
theorem dist_le_of_mem_compactBicombingHalf {A B : Set X} (hAbdd : Bornology.IsBounded A)
    (hBbdd : Bornology.IsBounded B) {t : unitInterval} {z z' : X}
    (hz : z ∈ compactBicombingHalf A B t) (hz' : z' ∈ compactBicombingHalf A B t) :
    dist z z' ≤ 2 * (t : ℝ) * Metric.hausdorffDist A B + Metric.diam A := by
  obtain ⟨a, ha, u, hu, hzu⟩ := mem_compactBicombingHalf_iff.1 hz
  obtain ⟨a', ha', u', hu', hzu'⟩ := mem_compactBicombingHalf_iff.1 hz'
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨a, ha⟩ ⟨u, hu.1⟩ hAbdd hBbdd
  have ha_le := Metric.infDist_le_hausdorffDist_of_mem ha hfin
  have ha'_le := Metric.infDist_le_hausdorffDist_of_mem ha' hfin
  have hd_aa' := Metric.dist_le_diam_of_mem hAbdd ha ha'
  calc
    dist z z' ≤ dist z a + dist a a' + dist a' z' := dist_triangle4 z a a' z'
    _ = (t : ℝ) * Metric.infDist a B + dist a a' + (t : ℝ) * Metric.infDist a' B := by
      rw [dist_comm z a, hzu.1, hu.2, hzu'.1, hu'.2]
    _ ≤ (t : ℝ) * Metric.hausdorffDist A B + Metric.diam A +
          (t : ℝ) * Metric.hausdorffDist A B := by
      gcongr <;> exact t.2.1
    _ = 2 * (t : ℝ) * Metric.hausdorffDist A B + Metric.diam A := by ring

/-- Boundedness of `compactBicombingHalf A B t` whenever $A$ and $B$ are bounded. -/
theorem isBounded_compactBicombingHalf {A B : Set X} (hAbdd : Bornology.IsBounded A)
    (hBbdd : Bornology.IsBounded B) (t : unitInterval) :
    Bornology.IsBounded (compactBicombingHalf A B t) :=
  Metric.isBounded_iff.2 ⟨2 * (t : ℝ) * Metric.hausdorffDist A B + Metric.diam A,
    fun _ hz _ hz' ↦ dist_le_of_mem_compactBicombingHalf hAbdd hBbdd hz hz'⟩

/-- In a proper metric space, `compactBicombingHalf A B t` is compact for compact $A, B$. -/
theorem isCompact_compactBicombingHalf [ProperSpace X] {A B : Set X} (hA : IsCompact A)
    (hB : IsCompact B) (t : unitInterval) : IsCompact (compactBicombingHalf A B t) :=
  Metric.isCompact_iff_isClosed_bounded.2
    ⟨isClosed_compactBicombingHalf hA hB t,
      isBounded_compactBicombingHalf hA.isBounded hB.isBounded t⟩

/-- In a proper metric space, $\Sigma(A, B, t)$ is compact for all $A, B \in K(X)$ and
$t \in [0, 1]$. -/
theorem isCompact_compactBicombingSet [ProperSpace X] (A B : TopologicalSpace.NonemptyCompacts X)
    (t : unitInterval) : IsCompact (compactBicombingSet (A : Set X) (B : Set X) t) := by
  rw [compactBicombingSet_eq_union_half]
  exact (isCompact_compactBicombingHalf A.isCompact B.isCompact t).union
    (isCompact_compactBicombingHalf B.isCompact A.isCompact (unitInterval.symm t))

/-- Whenever $X$ admits a geodesic bicombing, $\Sigma(A, B, t)$ is nonempty for all
$A, B \in K(X)$ and $t \in [0, 1]$. -/
theorem nonempty_compactBicombingSet (hσ : Nonempty (GeodesicBicombing X))
    (A B : TopologicalSpace.NonemptyCompacts X) (t : unitInterval) :
    (compactBicombingSet (A : Set X) (B : Set X) t).Nonempty := by
  obtain ⟨a, ha⟩ := A.nonempty
  obtain ⟨u, hu⟩ := IsCompact.metricProj_nonempty B.isCompact B.nonempty a
  obtain ⟨z, hz⟩ := geodesicSlice_nonempty hσ a u t
  exact ⟨z, mem_compactBicombingSet_iff.2 (Or.inl ⟨a, ha, u, hu, hz⟩)⟩

/-- Initial endpoint identity $\Sigma(A, B, 0) = A$ for $A, B \in K(X)$. -/
@[simp, grind =] theorem compactBicombingSet_zero (A B : TopologicalSpace.NonemptyCompacts X) :
    compactBicombingSet (A : Set X) (B : Set X) 0 = A := by
  ext x
  rw [mem_compactBicombingSet_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro (⟨a, ha, _, _, hx⟩ | ⟨_, _, v, hv, hx⟩) <;>
      rw [geodesicSlice_zero, mem_singleton_iff] at hx
    · exact hx ▸ ha
    · exact hx ▸ hv.1
  · obtain ⟨u, hu⟩ := IsCompact.metricProj_nonempty B.isCompact B.nonempty x
    exact Or.inl ⟨x, hx, u, hu, by simp⟩

/-- Terminal endpoint identity $\Sigma(A, B, 1) = B$ for $A, B \in K(X)$. -/
@[simp, grind =] theorem compactBicombingSet_one (A B : TopologicalSpace.NonemptyCompacts X) :
    compactBicombingSet (A : Set X) (B : Set X) 1 = B := by
  rw [← unitInterval.symm_zero, compactBicombingSet_symm (B : Set X) (A : Set X) 0,
    compactBicombingSet_zero]

private lemma infDist_compactBicombingSet_le (hσ : Nonempty (GeodesicBicombing X))
    (A B : TopologicalSpace.NonemptyCompacts X) (s t : unitInterval)
    {z : X} (hz : z ∈ compactBicombingSet (A : Set X) (B : Set X) s) :
    Metric.infDist z (compactBicombingSet (A : Set X) (B : Set X) t) ≤
      |(t : ℝ) - (s : ℝ)| * dist A B := by
  rcases mem_compactBicombingSet_iff.1 hz with ⟨a, ha, u, hu, hslice⟩ | ⟨b, hb, v, hv, hslice⟩
  · obtain ⟨z_t, hz_t, hdist⟩ := exists_mem_geodesicSlice_dist_eq hσ hslice t
    have hmem := mem_compactBicombingSet_iff.2 (Or.inl ⟨a, ha, u, hu, hz_t⟩)
    exact (Metric.infDist_le_dist_of_mem hmem).trans <|
      (hdist.trans (congrArg _ hu.2)).trans_le <|
        mul_le_mul_of_nonneg_left
          (Metric.infDist_le_hausdorffDist_of_mem ha (edist_ne_top A B)) (abs_nonneg _)
  · obtain ⟨z_t, hz_t, hdist⟩ := exists_mem_geodesicSlice_dist_eq hσ hslice t
    have hmem := mem_compactBicombingSet_iff.2 (Or.inr ⟨b, hb, v, hv, hz_t⟩)
    have hb_le : Metric.infDist b (A : Set X) ≤ dist A B := by
      rw [dist_comm A B]; exact Metric.infDist_le_hausdorffDist_of_mem hb (edist_ne_top B A)
    calc
      Metric.infDist z (compactBicombingSet (A : Set X) (B : Set X) t)
        ≤ dist z z_t := Metric.infDist_le_dist_of_mem hmem
      _ = |(t : ℝ) - (s : ℝ)| * Metric.infDist b (A : Set X) := by
        rw [hdist, dist_comm v b, hv.2]
      _ ≤ |(t : ℝ) - (s : ℝ)| * dist A B := mul_le_mul_of_nonneg_left hb_le (abs_nonneg _)

/-- Hausdorff distance bound $d_H(\Sigma(A, B, s), \Sigma(A, B, t)) \le |t - s|\,d_H(A, B)$ for
$A, B \in K(X)$ when $X$ admits a geodesic bicombing. -/
theorem hausdorffDist_compactBicombingSet_le (hσ : Nonempty (GeodesicBicombing X))
    (A B : TopologicalSpace.NonemptyCompacts X) (s t : unitInterval) :
    Metric.hausdorffDist (compactBicombingSet (A : Set X) (B : Set X) s)
        (compactBicombingSet (A : Set X) (B : Set X) t) ≤
      |(t : ℝ) - (s : ℝ)| * dist A B :=
  Metric.hausdorffDist_le_of_infDist (mul_nonneg (abs_nonneg _) dist_nonneg)
    (fun _ hz ↦ infDist_compactBicombingSet_le hσ A B s t hz)
    (fun _ hz ↦ by rw [abs_sub_comm]; exact infDist_compactBicombingSet_le hσ A B t s hz)

/-- The geodesic bicombing $\Sigma$ on $(K(X), d_H)$ for any proper metric space $X$ admitting a
geodesic bicombing. -/
def compactHyperspaceBicombing [ProperSpace X] (hσ : Nonempty (GeodesicBicombing X)) :
    GeodesicBicombing (TopologicalSpace.NonemptyCompacts X) :=
  GeodesicBicombing.ofDistLe
    (fun A B t ↦ ⟨⟨compactBicombingSet A B t, isCompact_compactBicombingSet A B t⟩,
      nonempty_compactBicombingSet hσ A B t⟩)
    (fun A B ↦ TopologicalSpace.NonemptyCompacts.ext (compactBicombingSet_zero A B))
    (fun A B ↦ TopologicalSpace.NonemptyCompacts.ext (compactBicombingSet_one A B))
    (fun A B s t ↦ TopologicalSpace.NonemptyCompacts.dist_eq.trans_le
      (hausdorffDist_compactBicombingSet_le hσ A B s t))

@[simp, grind =] theorem coe_compactHyperspaceBicombing [ProperSpace X]
    (hσ : Nonempty (GeodesicBicombing X)) (A B : TopologicalSpace.NonemptyCompacts X)
    (t : unitInterval) :
    ((compactHyperspaceBicombing hσ A B t : TopologicalSpace.NonemptyCompacts X) : Set X) =
      compactBicombingSet (A : Set X) (B : Set X) t := by
  rw [compactHyperspaceBicombing, GeodesicBicombing.ofDistLe_apply]
  rfl

/-- The compact-hyperspace bicombing $\Sigma$ is reversible:
$\Sigma(A, B, t) = \Sigma(B, A, 1 - t)$. -/
theorem isReversible_compactHyperspaceBicombing [ProperSpace X]
    (hσ : Nonempty (GeodesicBicombing X)) :
    (compactHyperspaceBicombing hσ).IsReversible :=
  GeodesicBicombing.isReversible_iff.2 fun A B t ↦ TopologicalSpace.NonemptyCompacts.ext <| by
    rw [coe_compactHyperspaceBicombing, coe_compactHyperspaceBicombing]
    exact (compactBicombingSet_symm (A : Set X) (B : Set X) t).symm

/-- Convenience constructor for `compactHyperspaceBicombing` on a proper geodesic metric space. -/
def compactHyperspaceBicombingOfGeodesic [ProperSpace X] [TauCeti.IsGeodesicSpace X] :
    GeodesicBicombing (TopologicalSpace.NonemptyCompacts X) :=
  compactHyperspaceBicombing ⟨GeodesicBicombing.ofIsGeodesicSpace X⟩

@[simp, grind =] theorem coe_compactHyperspaceBicombingOfGeodesic [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] (A B : TopologicalSpace.NonemptyCompacts X) (t : unitInterval) :
    ((compactHyperspaceBicombingOfGeodesic A B t : TopologicalSpace.NonemptyCompacts X) : Set X) =
      compactBicombingSet (A : Set X) (B : Set X) t := by
  rw [compactHyperspaceBicombingOfGeodesic, coe_compactHyperspaceBicombing]

theorem isReversible_compactHyperspaceBicombingOfGeodesic [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] :
    (compactHyperspaceBicombingOfGeodesic (X := X)).IsReversible :=
  isReversible_compactHyperspaceBicombing _

end CompactHyperspaceBicombing

/-! ### Sosov's Theorem on $(B(X), d_H)$, Midpoint Characterization, and Counterexample -/

section SosovLengthSpace

private lemma exists_between_dist_and_lt {X : Type*} [PseudoMetricSpace X] {x y : X} {c : ℝ≥0∞}
    (hc : edist x y < c) : ∃ r : ℝ, dist x y < r ∧ ENNReal.ofReal r < c := by
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · exact ⟨dist x y + 1, lt_add_one _, ENNReal.ofReal_lt_top⟩
  · rw [edist_dist] at hc
    have hcr_pos : 0 < c.toReal := ENNReal.toReal_pos (zero_le.trans_lt hc).ne' hc_top
    have hd_lt : dist x y < c.toReal := by
      have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hc_top).2 hc
      rwa [ENNReal.toReal_ofReal dist_nonneg] at hlt
    refine ⟨(dist x y + c.toReal) / 2, by linarith, ?_⟩
    calc
      ENNReal.ofReal ((dist x y + c.toReal) / 2)
        < ENNReal.ofReal c.toReal := (ENNReal.ofReal_lt_ofReal_iff hcr_pos).2 (by linarith)
      _ = c := ENNReal.ofReal_toReal hc_top

private lemma eVariationOn_Icc_le_of_lipschitzWith_unitInterval {Y : Type*} [PseudoMetricSpace Y]
    {f : unitInterval → Y} {r : ℝ} (hLip : LipschitzWith r.toNNReal f) :
    eVariationOn (fun t ↦ f (Set.projIcc 0 1 zero_le_one t)) (Set.Icc 0 1) ≤
      ENNReal.ofReal r := by
  have hLipOn : LipschitzOnWith r.toNNReal (fun t ↦ f (Set.projIcc 0 1 zero_le_one t))
      (Set.Icc 0 1) := fun s hs t ht ↦ by
    dsimp only
    rw [Set.projIcc_of_mem zero_le_one hs, Set.projIcc_of_mem zero_le_one ht]
    exact hLip ⟨s, hs⟩ ⟨t, ht⟩
  have hmaps : MapsTo id (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := fun _ ht ↦ ht
  have h := hLipOn.comp_eVariationOn_le hmaps
  rwa [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
    ENNReal.ofNNReal_toNNReal] at h

/-- Unconditional forward direction of Sosov's theorem: if $(X, d)$ is a length space, then the
closed-bounded hyperspace $(B(X), d_H)$ is a length space, without completeness assumptions. -/
theorem isLengthSpace_closedBoundeds_of_isLengthSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] : TauCeti.IsLengthSpace (Metric.ClosedBoundeds X) := by
  refine TauCeti.IsLengthSpace.of_exists_eVariationOn_lt fun A B c hc ↦ ?_
  classical
  obtain ⟨r, hr_dist, hr_c⟩ := exists_between_dist_and_lt hc
  have hr_pos : 0 < r := dist_nonneg.trans_lt hr_dist
  have hexA : ∀ a : (A : Set X), ∃ b ∈ B, ∃ γ : C(unitInterval, X),
      γ 0 = (a : X) ∧ γ 1 = b ∧ LipschitzWith r.toNNReal γ := fun a ↦ by
    obtain ⟨b, hb, hlt⟩ := Metric.ClosedBoundeds.exists_dist_lt_of_dist_lt a.2 hr_dist
    obtain ⟨γ, h0, h1, hLip⟩ := TauCeti.IsLengthSpace.exists_lipschitz_path hlt
    exact ⟨b, hb, γ, h0, h1, hLip⟩
  have hr_BA : dist B A < r := by rwa [dist_comm]
  have hexB : ∀ b : (B : Set X), ∃ a ∈ A, ∃ η : C(unitInterval, X),
      η 0 = a ∧ η 1 = (b : X) ∧ LipschitzWith r.toNNReal η := fun b ↦ by
    obtain ⟨a, ha, hlt⟩ := Metric.ClosedBoundeds.exists_dist_lt_of_dist_lt b.2 hr_BA
    rw [dist_comm] at hlt
    obtain ⟨η, h0, h1, hLip⟩ := TauCeti.IsLengthSpace.exists_lipschitz_path hlt
    exact ⟨a, ha, η, h0, h1, hLip⟩
  choose bOf hbOf γ hγ0 hγ1 hγLip using hexA
  choose aOf haOf η hη0 hη1 hηLip using hexB
  let S : unitInterval → Set X := fun u ↦
    Set.range (fun a : (A : Set X) ↦ γ a u) ∪ Set.range (fun b : (B : Set X) ↦ η b u)
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  have h_bdd_range : ∀ {U : Set X}, U.Nonempty → Bornology.IsBounded U →
      ∀ (g : U → C(unitInterval, X)) (u₀ u : unitInterval),
        (∀ c, g c u₀ = (c : X)) → (∀ c, LipschitzWith r.toNNReal (g c)) →
        Bornology.IsBounded (Set.range fun c : U ↦ g c u) := by
    intro U hUne hUbdd g u₀ u hg0 hgLip
    obtain ⟨c₀, _⟩ := hUne
    obtain ⟨RC, hRC⟩ := hUbdd.subset_closedBall c₀
    refine (Metric.isBounded_closedBall (x := c₀) (r := r + RC)).subset ?_
    rintro _ ⟨c, rfl⟩
    have hd := (hgLip c).dist_le_mul u u₀
    rw [hg0 c, Real.coe_toNNReal r hr_pos.le] at hd
    have hdu : dist u u₀ ≤ 1 := by
      change |(u : ℝ) - (u₀ : ℝ)| ≤ 1
      exact abs_le.2 ⟨by linarith [u.2.1, u₀.2.2], by linarith [u.2.2, u₀.2.1]⟩
    exact Metric.mem_closedBall.2 <|
      (dist_triangle _ (c : X) c₀).trans (add_le_add (by nlinarith)
        (Metric.mem_closedBall.1 (hRC c.2)))
  let Γ₀ : unitInterval → Metric.ClosedBoundeds X := fun u ↦
    ⟨closure (S u), ⟨⟨γ ⟨a₀, ha₀⟩ u, subset_closure (Or.inl ⟨⟨a₀, ha₀⟩, rfl⟩)⟩,
      isClosed_closure,
      ((h_bdd_range A.nonempty A.isBounded γ 0 u hγ0 hγLip).union
        (h_bdd_range B.nonempty B.isBounded η 1 u hη1 hηLip)).closure⟩⟩
  have hΓ₀_zero : Γ₀ 0 = A := Metric.ClosedBoundeds.ext <| by
    have hS0 : S 0 = (A : Set X) := Set.ext fun x ↦
      ⟨by
         rintro (⟨a, rfl⟩ | ⟨b, rfl⟩) <;> dsimp only
         · rw [hγ0]; exact a.2
         · rw [hη0]; exact haOf b,
       fun hx ↦ Or.inl ⟨⟨x, hx⟩, hγ0 ⟨x, hx⟩⟩⟩
    change closure (S 0) = (A : Set X); rw [hS0, A.isClosed.closure_eq]
  have hΓ₀_one : Γ₀ 1 = B := Metric.ClosedBoundeds.ext <| by
    have hS1 : S 1 = (B : Set X) := Set.ext fun x ↦
      ⟨by
         rintro (⟨a, rfl⟩ | ⟨b, rfl⟩) <;> dsimp only
         · rw [hγ1]; exact hbOf a
         · rw [hη1]; exact b.2,
       fun hx ↦ Or.inr ⟨⟨x, hx⟩, hη1 ⟨x, hx⟩⟩⟩
    change closure (S 1) = (B : Set X); rw [hS1, B.isClosed.closure_eq]
  have hΓ₀_lip : LipschitzWith r.toNNReal Γ₀ := fun u v ↦ by
    change Metric.hausdorffEDist (closure (S u)) (closure (S v)) ≤ r.toNNReal * edist u v
    rw [Metric.hausdorffEDist_closure]
    refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨γ a v, Or.inl ⟨a, rfl⟩, hγLip a u v⟩
      · exact ⟨η b v, Or.inr ⟨b, rfl⟩, hηLip b u v⟩
    · rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨γ a u, Or.inl ⟨a, rfl⟩, by rw [edist_comm u v]; exact hγLip a v u⟩
      · exact ⟨η b u, Or.inr ⟨b, rfl⟩, by rw [edist_comm u v]; exact hηLip b v u⟩
  let Γ : ℝ → Metric.ClosedBoundeds X := fun t ↦ Γ₀ (Set.projIcc 0 1 zero_le_one t)
  exact ⟨Γ, ⟨(hΓ₀_lip.continuous.comp continuous_projIcc).continuousOn,
    by simpa [Γ] using hΓ₀_zero, by simpa [Γ] using hΓ₀_one⟩,
    (eVariationOn_Icc_le_of_lipschitzWith_unitInterval hΓ₀_lip).trans_lt hr_c⟩

private lemma isometry_hausdorffEDist_image {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {ι : X → Y} (hι : Isometry ι) (A B : Set X) :
    Metric.hausdorffEDist (ι '' A) (ι '' B) = Metric.hausdorffEDist A B := by
  have hdir : ∀ U V : Set X,
      (⨆ y ∈ ι '' U, Metric.infEDist y (ι '' V)) = ⨆ x ∈ U, Metric.infEDist x V := fun U V ↦ by
    refine le_antisymm (iSup₂_le ?_) (iSup₂_le fun x hx ↦ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      refine le_iSup₂_of_le x hx (le_iInf₂ fun z hz ↦ ?_)
      rw [← hι.edist_eq]
      exact Metric.infEDist_le_edist_of_mem (mem_image_of_mem ι hz)
    · refine le_iSup₂_of_le (ι x) (mem_image_of_mem ι hx) ?_
      refine le_iInf₂ ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [hι.edist_eq]
      exact Metric.infEDist_le_edist_of_mem hz
  simp only [Metric.hausdorffEDist_def, hdir]

private lemma preimage_closure_image_of_isometry {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ι : X → Y} (hι : Isometry ι) {A : Set X} (hA : IsClosed A) :
    ι ⁻¹' closure (ι '' A) = A := by
  ext x
  simp only [mem_preimage, Metric.mem_closure_iff]
  refine ⟨fun h ↦ ?_, fun hx ε hε ↦ ⟨ι x, mem_image_of_mem ι hx, by simpa using hε⟩⟩
  rw [← hA.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨a, ha, rfl⟩, hdist⟩ := h ε hε
  exact ⟨a, ha, by rwa [hι.dist_eq] at hdist⟩

private lemma infDist_preimage_cthickening_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] {ι : X → Y} (hι_iso : Isometry ι) (hι_dense : DenseRange ι)
    {S : Set Y} (hSne : S.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    (ι ⁻¹' Metric.cthickening δ S).Nonempty ∧
      ∀ x : X,
        Metric.infDist x (ι ⁻¹' Metric.cthickening δ S) ≤
          max 0 (Metric.infDist (ι x) S - δ) := by
  have hne : (ι ⁻¹' Metric.cthickening δ S).Nonempty := by
    obtain ⟨p, hp⟩ := hSne
    obtain ⟨x₀, hx₀⟩ := Metric.denseRange_iff.1 hι_dense p δ hδ
    exact ⟨x₀, (Metric.infEDist_le_edist_of_mem hp).trans <|
      (edist_dist (ι x₀) p).trans_le (ENNReal.ofReal_le_ofReal (by rw [dist_comm]; exact hx₀.le))⟩
  refine ⟨hne, fun x ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  by_cases hlt : Metric.infDist (ι x) S ≤ δ
  · have hx_mem : x ∈ ι ⁻¹' Metric.cthickening δ S := by
      rwa [mem_preimage, Metric.mem_cthickening_iff,
        ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hSne) hδ.le, ← Metric.infDist]
    have h0 := Metric.infDist_le_dist_of_mem hx_mem (x := x)
    rw [dist_self] at h0
    linarith [le_max_left 0 (Metric.infDist (ι x) S - δ)]
  · push Not at hlt
    set μ := min (δ / 2) (ε / 4)
    have hμ_pos : 0 < μ := lt_min (half_pos hδ) (by positivity)
    have hμ_δ : μ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hμ_ε : 4 * μ ≤ ε := by linarith [min_le_right (δ / 2) (ε / 4)]
    obtain ⟨p, hp, hxp_lt⟩ :=
      (Metric.infDist_lt_iff hSne).1 (lt_add_of_pos_right (Metric.infDist (ι x) S) hμ_pos)
    have hδ_le_xp : δ ≤ dist (ι x) p := hlt.le.trans (Metric.infDist_le_dist_of_mem hp)
    set R := dist (ι x) p + μ
    have hR_pos : 0 < R := by linarith
    obtain ⟨γ, hγ0, hγ1, hγLip⟩ :=
      TauCeti.IsLengthSpace.exists_lipschitz_path (lt_add_of_pos_right (dist (ι x) p) hμ_pos)
    let u : unitInterval := ⟨1 - (δ - μ) / R,
      sub_nonneg.2 ((div_le_one hR_pos).2 (by linarith)),
      sub_le_self 1 (div_nonneg (by linarith) hR_pos.le)⟩
    have hy'_p : dist (γ u) p ≤ δ - μ := by
      have hd := hγLip.dist_le_mul u 1
      rw [hγ1, Real.coe_toNNReal R hR_pos.le] at hd
      have hdu : dist u (1 : unitInterval) = (δ - μ) / R := by
        change |(1 - (δ - μ) / R) - 1| = (δ - μ) / R
        rw [show (1 - (δ - μ) / R) - 1 = -((δ - μ) / R) by ring, abs_neg,
          abs_of_nonneg (div_nonneg (by linarith) hR_pos.le)]
      rwa [hdu, mul_div_cancel₀ _ hR_pos.ne'] at hd
    have hx_y' : dist (ι x) (γ u) ≤ R - (δ - μ) := by
      have hd := hγLip.dist_le_mul 0 u
      rw [hγ0, Real.coe_toNNReal R hR_pos.le] at hd
      have hdu : dist (0 : unitInterval) u = 1 - (δ - μ) / R := by
        change |0 - (u : ℝ)| = 1 - (δ - μ) / R; rw [zero_sub, abs_neg, abs_of_nonneg u.2.1]
      rw [hdu] at hd
      have hmul : R * (1 - (δ - μ) / R) = R - (δ - μ) := by field_simp [hR_pos.ne']
      linarith
    obtain ⟨x', hx'⟩ := Metric.denseRange_iff.1 hι_dense (γ u) μ hμ_pos
    have hx'_mem : x' ∈ ι ⁻¹' Metric.cthickening δ S := by
      rw [mem_preimage, Metric.mem_cthickening_iff]
      have hd_p : dist (ι x') p ≤ δ := by
        have htri := dist_triangle (ι x') (γ u) p
        rw [dist_comm (ι x') (γ u)] at htri; linarith
      exact (Metric.infEDist_le_edist_of_mem hp).trans <|
        (edist_dist (ι x') p).trans_le (ENNReal.ofReal_le_ofReal hd_p)
    calc
      Metric.infDist x (ι ⁻¹' Metric.cthickening δ S)
        ≤ dist x x' := Metric.infDist_le_dist_of_mem hx'_mem
      _ ≤ (dist (ι x) (γ u) + dist (γ u) (ι x')) := by
        rw [← hι_iso.dist_eq]; exact dist_triangle _ _ _
      _ ≤ max 0 (Metric.infDist (ι x) S - δ) + ε := by
        linarith [le_max_right 0 (Metric.infDist (ι x) S - δ)]

/-- Exact characterization of $(B(X), d_H)$ being a length space for an arbitrary (not necessarily
complete) metric space $X$: $(B(X), d_H)$ is a length space if and only if $X$ admits
$\varepsilon$-approximate midpoints for every $\varepsilon > 0$. -/
theorem isLengthSpace_closedBoundeds_iff_exists_isApproxMidpoint {X : Type*} [MetricSpace X] :
    TauCeti.IsLengthSpace (Metric.ClosedBoundeds X) ↔
      ∀ ε > 0, ∀ x y : X, ∃ m : X, Metric.IsApproxMidpoint ε x m y := by
  refine ⟨fun hL ε hε x y ↦ ?_, fun hmid ↦ ?_⟩
  · let sx := Metric.ClosedBoundeds.singleton x
    let sy := Metric.ClosedBoundeds.singleton y
    have hr : dist sx sy < dist x y + 2 * ε := by
      rw [Metric.ClosedBoundeds.dist_singleton]; linarith
    obtain ⟨f, hf0, hf1, hLip⟩ := TauCeti.IsLengthSpace.exists_lipschitz_path hr
    let tMid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨m, hm⟩ := (f tMid).nonempty
    refine ⟨m, Metric.isApproxMidpoint_iff.2 ⟨?_, ?_⟩⟩
    · have hd := hLip.dist_le_mul 0 tMid
      rw [hf0, Real.coe_toNNReal _ (by positivity),
        show dist (0 : unitInterval) tMid = 1 / 2 by change |(0 : ℝ) - 1 / 2| = _; norm_num] at hd
      have hxm : dist x m ≤ dist sx (f tMid) := by
        rw [dist_comm x m, ← Metric.infDist_singleton, ← Metric.ClosedBoundeds.coe_singleton x,
          dist_comm sx]
        exact (f tMid).infDist_le_dist_of_mem hm
      linarith
    · have hd := hLip.dist_le_mul tMid 1
      rw [hf1, Real.coe_toNNReal _ (by positivity),
        show dist tMid (1 : unitInterval) = 1 / 2 by change |(1 / 2 : ℝ) - 1| = _; norm_num] at hd
      have hmy : dist m y ≤ dist (f tMid) sy := by
        rw [← Metric.infDist_singleton, ← Metric.ClosedBoundeds.coe_singleton y]
        exact (f tMid).infDist_le_dist_of_mem hm
      linarith
  · let Y := UniformSpace.Completion X
    let ι : X → Y := (↑)
    have hι_iso : Isometry ι := UniformSpace.Completion.coe_isometry
    have hι_dense : DenseRange ι := UniformSpace.Completion.denseRange_coe
    have hY_len : TauCeti.IsLengthSpace Y := by
      rw [TauCeti.isLengthSpace_iff_exists_isApproxMidpoint]
      intro y₁ y₂ ε hε
      obtain ⟨x₁, hx₁⟩ := Metric.denseRange_iff.1 hι_dense y₁ (ε / 4) (by positivity)
      obtain ⟨x₂, hx₂⟩ := Metric.denseRange_iff.1 hι_dense y₂ (ε / 4) (by positivity)
      obtain ⟨m, hm⟩ := hmid (ε / 2) (by positivity) x₁ x₂
      rw [Metric.isApproxMidpoint_iff] at hm
      have h12 : dist x₁ x₂ ≤ dist y₁ y₂ + ε / 2 := by
        have htri := dist_triangle4 (ι x₁) y₁ y₂ (ι x₂)
        rw [hι_iso.dist_eq, dist_comm (ι x₁) y₁] at htri; linarith
      refine ⟨ι m, Metric.isApproxMidpoint_iff.2 ⟨?_, ?_⟩⟩
      · have htri := dist_triangle y₁ (ι x₁) (ι m)
        rw [hι_iso.dist_eq] at htri; linarith [hm.1]
      · have htri := dist_triangle (ι m) (ι x₂) y₂
        rw [hι_iso.dist_eq, dist_comm (ι x₂) y₂] at htri; linarith [hm.2]
    have hCB_Y : TauCeti.IsLengthSpace (Metric.ClosedBoundeds Y) :=
      isLengthSpace_closedBoundeds_of_isLengthSpace
    refine TauCeti.IsLengthSpace.of_exists_eVariationOn_lt fun A B c hc ↦ ?_
    obtain ⟨r, hr_dist, hr_c⟩ := exists_between_dist_and_lt hc
    have hr_pos : 0 < r := dist_nonneg.trans_lt hr_dist
    set η := (r - dist A B) / 2
    have hη_pos : 0 < η := half_pos (sub_pos.2 hr_dist)
    set L := dist A B + η
    have hL_pos : 0 < L := by positivity
    let liftSet : Metric.ClosedBoundeds X → Metric.ClosedBoundeds Y := fun C ↦
      ⟨closure (ι '' (C : Set X)), ⟨(C.nonempty.image ι).closure, isClosed_closure,
        (hι_iso.lipschitzWith.isBounded_image C.isBounded).closure⟩⟩
    have hL_gt : dist (liftSet A) (liftSet B) < L := by
      have hd : dist (liftSet A) (liftSet B) = dist A B := by
        rw [Metric.ClosedBoundeds.dist_eq, Metric.ClosedBoundeds.dist_eq, Metric.hausdorffDist,
          Metric.hausdorffDist]
        change (Metric.hausdorffEDist (closure (ι '' A)) (closure (ι '' B))).toReal = _
        rw [Metric.hausdorffEDist_closure, isometry_hausdorffEDist_image hι_iso]
      linarith
    obtain ⟨J, hJ0, hJ1, hJLip⟩ := TauCeti.IsLengthSpace.exists_lipschitz_path hL_gt
    let δ : unitInterval → ℝ := fun u ↦ η * min (u : ℝ) (1 - (u : ℝ))
    have hδ_nonneg : ∀ u, 0 ≤ δ u := fun u ↦
      mul_nonneg hη_pos.le (le_min u.2.1 (unitInterval.one_sub_nonneg u))
    have hδ_zero_iff : ∀ u, δ u = 0 ↔ u = 0 ∨ u = 1 := fun u ↦ by
      simp only [δ, mul_eq_zero, hη_pos.ne', false_or]
      refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
      rcases min_choice (u : ℝ) (1 - (u : ℝ)) with hmin | hmin <;> rw [hmin] at h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext (show (u : ℝ) = 1 by linarith))
    have hδ_lip : ∀ u v : unitInterval, |δ u - δ v| ≤ η * dist u v := fun u v ↦ by
      have hmin_lip : |min (u : ℝ) (1 - (u : ℝ)) - min (v : ℝ) (1 - (v : ℝ))| ≤
          |(u : ℝ) - (v : ℝ)| := by
        have habs1 := le_abs_self ((u : ℝ) - (v : ℝ))
        have habs2 := neg_le_abs ((u : ℝ) - (v : ℝ))
        rw [abs_le]
        rcases le_total (u : ℝ) (1 - (u : ℝ)) with hu | hu <;>
          rcases le_total (v : ℝ) (1 - (v : ℝ)) with hv | hv
        · rw [min_eq_left hu, min_eq_left hv]; constructor <;> linarith
        · rw [min_eq_left hu, min_eq_right hv]; constructor <;> linarith
        · rw [min_eq_right hu, min_eq_left hv]; constructor <;> linarith
        · rw [min_eq_right hu, min_eq_right hv]; constructor <;> linarith
      calc
        |δ u - δ v| = η * |min (u : ℝ) (1 - (u : ℝ)) - min (v : ℝ) (1 - (v : ℝ))| := by
          simp only [δ, ← mul_sub, abs_mul, abs_of_pos hη_pos]
        _ ≤ η * dist u v := mul_le_mul_of_nonneg_left hmin_lip hη_pos.le
    let rawK : unitInterval → Set X := fun u ↦ ι ⁻¹' Metric.cthickening (δ u) (J u : Set Y)
    have hrawK_end : ∀ (u : unitInterval) (C : Metric.ClosedBoundeds X),
        δ u = 0 → J u = liftSet C → rawK u = (C : Set X) := fun u C hδu hJu ↦ by
      simp only [rawK, hδu, hJu, Metric.cthickening_zero]
      change ι ⁻¹' closure (closure (ι '' (C : Set X))) = (C : Set X)
      rw [closure_closure, preimage_closure_image_of_isometry hι_iso C.isClosed]
    have hrawK_zero : rawK 0 = (A : Set X) := hrawK_end 0 A ((hδ_zero_iff 0).2 (Or.inl rfl)) hJ0
    have hrawK_one : rawK 1 = (B : Set X) := hrawK_end 1 B ((hδ_zero_iff 1).2 (Or.inr rfl)) hJ1
    have hK_cb : ∀ u, Metric.IsClosedBounded (rawK u) := fun u ↦ by
      by_cases h01 : u = 0 ∨ u = 1
      · rcases h01 with rfl | rfl
        · exact hrawK_zero ▸ A.isClosedBounded
        · exact hrawK_one ▸ B.isClosedBounded
      · have hδ_pos : 0 < δ u := lt_of_le_of_ne (hδ_nonneg u) (Ne.symm (mt (hδ_zero_iff u).1 h01))
        refine ⟨(infDist_preimage_cthickening_le hι_iso hι_dense (J u).nonempty hδ_pos).1,
          Metric.isClosed_cthickening.preimage hι_iso.continuous, ?_⟩
        obtain ⟨y₀, _⟩ := (J u).nonempty
        obtain ⟨R₀, hR₀⟩ := (J u).isBounded.subset_closedBall y₀
        refine Metric.isBounded_iff.2 ⟨2 * (R₀ + δ u + 1), fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
        have h_in : ∀ x, x ∈ rawK u → dist (ι x) y₀ ≤ R₀ + δ u + 1 := fun x hx ↦ by
          rw [mem_preimage, Metric.mem_cthickening_iff,
            ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top (J u).nonempty) hδ_pos.le,
            ← Metric.infDist] at hx
          obtain ⟨p, hp, hxp⟩ := (Metric.infDist_lt_iff (J u).nonempty).1
            (lt_add_one (Metric.infDist (ι x) (J u)))
          linarith [dist_triangle (ι x) p y₀, Metric.mem_closedBall.1 (hR₀ hp)]
        have htri := dist_triangle (ι x₁) y₀ (ι x₂)
        rw [hι_iso.dist_eq, dist_comm y₀ (ι x₂)] at htri
        linarith [h_in x₁ hx₁, h_in x₂ hx₂]
    let K : unitInterval → Metric.ClosedBoundeds X := fun u ↦ ⟨rawK u, hK_cb u⟩
    have hK_dir : ∀ (u v : unitInterval) {x : X}, x ∈ rawK u →
        Metric.infDist x (rawK v) ≤ r * dist u v := fun u v x hx ↦ by
      have hx_Ju : Metric.infDist (ι x) (J u : Set Y) ≤ δ u := by
        rwa [mem_preimage, Metric.mem_cthickening_iff,
          ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top (J u).nonempty) (hδ_nonneg u),
          ← Metric.infDist] at hx
      have hd_Juv : dist (J u) (J v) ≤ L * dist u v := by
        simpa [Real.coe_toNNReal L hL_pos.le] using hJLip.dist_le_mul u v
      have hx_Jv : Metric.infDist (ι x) (J v : Set Y) ≤ δ u + L * dist u v := by
        have hle : Metric.infDist (ι x) (J v : Set Y) ≤
            Metric.infDist (ι x) (J u : Set Y) + dist (J u) (J v) :=
          Metric.infDist_le_infDist_add_hausdorffDist (edist_ne_top (J u) (J v))
        exact hle.trans (add_le_add hx_Ju hd_Juv)
      have h_budget : |δ u - δ v| + L * dist u v ≤ r * dist u v := by
        have hLr : L + η = r := by simp [L, η]; ring
        nlinarith [hδ_lip u v, dist_nonneg (x := u) (y := v)]
      by_cases hv01 : v = 0 ∨ v = 1
      · have hv_end : ∀ (C : Metric.ClosedBoundeds X), δ v = 0 → J v = liftSet C →
            rawK v = (C : Set X) → Metric.infDist x (rawK v) ≤ r * dist u v :=
          fun C hδv hJv hKv ↦ by
            rw [hKv]
            have heq : Metric.infDist (ι x) (J v : Set Y) = Metric.infDist x (C : Set X) := by
              rw [hJv]; change Metric.infDist (ι x) (closure (ι '' (C : Set X))) = _
              rw [Metric.infDist_closure, Metric.infDist_image hι_iso]
            rw [heq] at hx_Jv
            have h1 : δ u + L * dist u v ≤ |δ u - δ v| + L * dist u v := by
              rw [hδv, sub_zero, abs_of_nonneg (hδ_nonneg u)]
            exact hx_Jv.trans (h1.trans h_budget)
        rcases hv01 with rfl | rfl
        · exact hv_end A ((hδ_zero_iff 0).2 (Or.inl rfl)) hJ0 hrawK_zero
        · exact hv_end B ((hδ_zero_iff 1).2 (Or.inr rfl)) hJ1 hrawK_one
      · have hδv_pos : 0 < δ v :=
          lt_of_le_of_ne (hδ_nonneg v) (Ne.symm (mt (hδ_zero_iff v).1 hv01))
        refine ((infDist_preimage_cthickening_le hι_iso hι_dense (J v).nonempty hδv_pos).2 x).trans
          (max_le (mul_nonneg hr_pos.le dist_nonneg) ?_)
        linarith [le_abs_self (δ u - δ v)]
    have hK_lip : LipschitzWith r.toNNReal K := LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.coe_toNNReal r hr_pos.le, Metric.ClosedBoundeds.dist_eq]
      exact Metric.hausdorffDist_le_of_infDist (mul_nonneg hr_pos.le dist_nonneg)
        (fun x hx ↦ hK_dir u v hx) (fun y hy ↦ by rw [dist_comm u v]; exact hK_dir v u hy)
    let Γ : ℝ → Metric.ClosedBoundeds X := fun t ↦ K (Set.projIcc 0 1 zero_le_one t)
    exact ⟨Γ, ⟨(hK_lip.continuous.comp continuous_projIcc).continuousOn,
      by simpa [Γ] using Metric.ClosedBoundeds.ext hrawK_zero,
      by simpa [Γ] using Metric.ClosedBoundeds.ext hrawK_one⟩,
      (eVariationOn_Icc_le_of_lipschitzWith_unitInterval hK_lip).trans_lt hr_c⟩

/-- Sosov's theorem on complete metric spaces: $(B(X), d_H)$ is a length space if and only if
$(X, d)$ is a length space. -/
theorem isLengthSpace_closedBoundeds_iff {X : Type*} [MetricSpace X] [CompleteSpace X] :
    TauCeti.IsLengthSpace (Metric.ClosedBoundeds X) ↔ TauCeti.IsLengthSpace X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isLengthSpace_closedBoundeds_of_isLengthSpace⟩
  rw [TauCeti.isLengthSpace_iff_exists_isApproxMidpoint]
  exact fun x y ε hε ↦ (isLengthSpace_closedBoundeds_iff_exists_isApproxMidpoint.1 h) ε hε x y

/-- The incomplete punctured real line $\mathbb{R} \setminus \{0\}$. -/
abbrev PuncturedReal : Type := {x : ℝ // x ≠ 0}

/-- The punctured real line $\mathbb{R} \setminus \{0\}$ is disconnected, hence not a length
space. -/
theorem not_isLengthSpace_puncturedReal : ¬ TauCeti.IsLengthSpace PuncturedReal := by
  intro hL
  obtain ⟨γ⟩ := TauCeti.IsLengthSpace.joined (⟨-1, by norm_num⟩ : PuncturedReal) ⟨1, by norm_num⟩
  let f : ℝ → ℝ := fun t ↦ (γ (Set.projIcc 0 1 zero_le_one t) : ℝ)
  have hf_cont : Continuous f :=
    continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by simp [f]
  obtain ⟨t, _, hft⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn hmem
  exact (γ (Set.projIcc 0 1 zero_le_one t)).2 hft

/-- Every pair of points in `PuncturedReal` admits an $\varepsilon$-approximate midpoint for every
$\varepsilon > 0$. -/
theorem exists_isApproxMidpoint_puncturedReal (ε : ℝ) (hε : 0 < ε) (x y : PuncturedReal) :
    ∃ m : PuncturedReal, Metric.IsApproxMidpoint ε x m y := by
  let mid : ℝ := ((x : ℝ) + (y : ℝ)) / 2
  by_cases h0 : mid = 0
  · have hsum : (x : ℝ) + (y : ℝ) = 0 := by simp only [mid] at h0; linarith
    refine ⟨⟨ε / 2, by positivity⟩, Metric.isApproxMidpoint_iff.2 ⟨?_, ?_⟩⟩
    · change |(x : ℝ) - ε / 2| ≤ |(x : ℝ) - (y : ℝ)| / 2 + ε
      have hxy : (y : ℝ) = -(x : ℝ) := by linarith
      have habs := abs_sub (x : ℝ) (ε / 2)
      rw [abs_of_pos (half_pos hε)] at habs
      rw [hxy, show (x : ℝ) - -(x : ℝ) = 2 * (x : ℝ) by ring, abs_mul, abs_two]
      linarith
    · change |ε / 2 - (y : ℝ)| ≤ |(x : ℝ) - (y : ℝ)| / 2 + ε
      have hxy : (x : ℝ) = -(y : ℝ) := by linarith
      have habs := abs_sub (ε / 2) (y : ℝ)
      rw [abs_of_pos (half_pos hε)] at habs
      rw [hxy, show -(y : ℝ) - (y : ℝ) = -(2 * (y : ℝ)) by ring, abs_neg, abs_mul, abs_two]
      linarith
  · refine ⟨⟨mid, h0⟩, Metric.isApproxMidpoint_iff.2 ⟨?_, ?_⟩⟩
    · change |(x : ℝ) - mid| ≤ |(x : ℝ) - (y : ℝ)| / 2 + ε
      rw [show (x : ℝ) - mid = ((x : ℝ) - (y : ℝ)) / 2 by simp [mid]; ring, abs_div, abs_two]
      linarith
    · change |mid - (y : ℝ)| ≤ |(x : ℝ) - (y : ℝ)| / 2 + ε
      rw [show mid - (y : ℝ) = ((x : ℝ) - (y : ℝ)) / 2 by simp [mid]; ring, abs_div, abs_two]
      linarith

/-- On the incomplete punctured real line $X = \mathbb{R} \setminus \{0\}$, the hyperspace
$(B(X), d_H)$ is a length space even though $(X, d)$ is not a length space. -/
theorem isLengthSpace_closedBoundeds_puncturedReal :
    TauCeti.IsLengthSpace (Metric.ClosedBoundeds PuncturedReal) :=
  isLengthSpace_closedBoundeds_iff_exists_isApproxMidpoint.2 exists_isApproxMidpoint_puncturedReal

end SosovLengthSpace

/-! ### Geodesicity of $(K(X), d_H)$ for Proper Metric Spaces -/

section HausdorffGeodesic

/-- For any proper metric space $(X, d)$, the compact hyperspace $(K(X), d_H)$ is a geodesic space
if and only if $(X, d)$ is a geodesic space. -/
theorem isGeodesicSpace_nonemptyCompacts_iff {X : Type*} [MetricSpace X] [ProperSpace X] :
    TauCeti.IsGeodesicSpace (TopologicalSpace.NonemptyCompacts X) ↔
      TauCeti.IsGeodesicSpace X := by
  refine ⟨fun hG ↦ ?_, fun _ ↦ (compactHyperspaceBicombingOfGeodesic (X := X)).toIsGeodesicSpace⟩
  rw [TauCeti.isGeodesicSpace_iff_exists_isMetricMidpoint]
  intro x y
  let sx : TopologicalSpace.NonemptyCompacts X := {x}
  let sy : TopologicalSpace.NonemptyCompacts X := {y}
  obtain ⟨Γ, hΓ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment sx sy
  have hmid := Metric.isMetricMidpoint_iff.1 hΓ.isMetricMidpoint_apply_half
  have hds : dist sx sy = dist x y :=
    TopologicalSpace.NonemptyCompacts.isometry_singleton.dist_eq x y
  obtain ⟨m, hm⟩ := (Γ (1 / 2)).nonempty
  refine ⟨m, Metric.isMetricMidpoint_iff_dist_le.2 ⟨?_, ?_⟩⟩
  · have hxm : dist x m ≤ dist sx (Γ (1 / 2)) := by
      rw [dist_comm x m, ← Metric.infDist_singleton, dist_comm sx]
      exact Metric.infDist_le_hausdorffDist_of_mem hm (edist_ne_top (Γ (1 / 2)) sx)
    linarith [hmid.1, hds]
  · have hmy : dist m y ≤ dist (Γ (1 / 2)) sy := by
      rw [← Metric.infDist_singleton]
      exact Metric.infDist_le_hausdorffDist_of_mem hm (edist_ne_top (Γ (1 / 2)) sy)
    linarith [hmid.2, hds]

end HausdorffGeodesic

/-! ### Explicit Counterexamples on $[0, 1]$ -/

section UnitIntervalExamples

private lemma infDist_insert_eq_min {X : Type*} [PseudoMetricSpace X] (x a : X) {s : Set X}
    (hs : s.Nonempty) :
    Metric.infDist x (insert a s) = min (dist x a) (Metric.infDist x s) := by
  have h1 : Metric.infEDist x (insert a s) = min (edist x a) (Metric.infEDist x s) := by
    rw [Set.insert_eq, Metric.infEDist_union, Metric.infEDist_singleton]
  rw [Metric.infDist, h1,
    ENNReal.toReal_min (edist_ne_top x a) (Metric.infEDist_ne_top hs), ← dist_edist,
    ← Metric.infDist]

private lemma infDist_pair {X : Type*} [PseudoMetricSpace X] (x a b : X) :
    Metric.infDist x ({a, b} : Set X) = min (dist x a) (dist x b) := by
  rw [infDist_insert_eq_min x a (singleton_nonempty b), Metric.infDist_singleton]

private lemma infDist_triple {X : Type*} [PseudoMetricSpace X] (x a b c : X) :
    Metric.infDist x ({a, b, c} : Set X) = min (dist x a) (min (dist x b) (dist x c)) := by
  rw [infDist_insert_eq_min x a ⟨b, mem_insert b {c}⟩, infDist_pair]

private lemma infDist_quad {X : Type*} [PseudoMetricSpace X] (x a b c d : X) :
    Metric.infDist x ({a, b, c, d} : Set X) =
      min (dist x a) (min (dist x b) (min (dist x c) (dist x d))) := by
  rw [infDist_insert_eq_min x a ⟨b, mem_insert b {c, d}⟩, infDist_triple]

private lemma geodesicSlice_unitInterval_eq_singleton (a b t : unitInterval) :
    geodesicSlice a b t = {convexSubsetBicombing (convex_Icc (0 : ℝ) 1) a b t} := by
  ext x
  rw [mem_geodesicSlice_iff, mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext ?_, fun hx ↦ hx ▸
    (convexSubsetBicombing (convex_Icc (0 : ℝ) 1)).apply_mem_geodesicSlice a b t⟩
  have h1' : dist (a : ℝ) (x : ℝ) = (t : ℝ) * dist (a : ℝ) (b : ℝ) := h1
  have h2' : dist (x : ℝ) (b : ℝ) = (1 - (t : ℝ)) * dist (a : ℝ) (b : ℝ) := h2
  have hlin := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul h1' h2'
  rw [AffineMap.lineMap_apply_module] at hlin
  rw [coe_convexSubsetBicombing_apply]
  exact hlin

/-- The midpoint parameter $1/2 \in [0, 1]$. -/
abbrev unitHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The two-point compact subset $A = \{0, 1\} \in K([0, 1])$. -/
def exampleSetA : TopologicalSpace.NonemptyCompacts unitInterval :=
  ⟨⟨{(0 : unitInterval), (1 : unitInterval)},
      ((Set.finite_singleton _).insert _).isCompact⟩,
    ⟨0, mem_insert _ _⟩⟩

@[simp, grind =] theorem coe_exampleSetA :
    ((exampleSetA : TopologicalSpace.NonemptyCompacts unitInterval) : Set unitInterval) =
      {(0 : unitInterval), (1 : unitInterval)} := by rfl

/-- The two-point compact subset $B = \{3/10, 4/10\} \in K([0, 1])$. -/
def exampleSetB : TopologicalSpace.NonemptyCompacts unitInterval :=
  ⟨⟨{⟨3 / 10, by norm_num, by norm_num⟩, ⟨4 / 10, by norm_num, by norm_num⟩},
      ((Set.finite_singleton _).insert _).isCompact⟩,
    ⟨⟨3 / 10, by norm_num, by norm_num⟩, mem_insert _ _⟩⟩

@[simp, grind =] theorem coe_exampleSetB :
    ((exampleSetB : TopologicalSpace.NonemptyCompacts unitInterval) : Set unitInterval) =
      {⟨3 / 10, by norm_num, by norm_num⟩, ⟨4 / 10, by norm_num, by norm_num⟩} := by rfl

/-- The two-point compact subset $C = \{1/10, 3/5\} \in K([0, 1])$. -/
def exampleSetC : TopologicalSpace.NonemptyCompacts unitInterval :=
  ⟨⟨{⟨1 / 10, by norm_num, by norm_num⟩, ⟨3 / 5, by norm_num, by norm_num⟩},
      ((Set.finite_singleton _).insert _).isCompact⟩,
    ⟨⟨1 / 10, by norm_num, by norm_num⟩, mem_insert _ _⟩⟩

@[simp, grind =] theorem coe_exampleSetC :
    ((exampleSetC : TopologicalSpace.NonemptyCompacts unitInterval) : Set unitInterval) =
      {⟨1 / 10, by norm_num, by norm_num⟩, ⟨3 / 5, by norm_num, by norm_num⟩} := by rfl

/-- The four-point pairwise-midpoint set $M = \{3/20, 1/5, 13/20, 7/10\} \subseteq [0, 1]$. -/
def exampleMidJoinSet : Set unitInterval :=
  {⟨3 / 20, by norm_num, by norm_num⟩, ⟨1 / 5, by norm_num, by norm_num⟩,
    ⟨13 / 20, by norm_num, by norm_num⟩, ⟨7 / 10, by norm_num, by norm_num⟩}

theorem exampleMidJoinSet_def :
    exampleMidJoinSet =
      {⟨3 / 20, by norm_num, by norm_num⟩, ⟨1 / 5, by norm_num, by norm_num⟩,
        ⟨13 / 20, by norm_num, by norm_num⟩, ⟨7 / 10, by norm_num, by norm_num⟩} := by rfl

/-- `exampleMidJoinSet` packaged as an element of $K([0, 1])$. -/
def exampleMidJoinCompact : TopologicalSpace.NonemptyCompacts unitInterval :=
  ⟨⟨exampleMidJoinSet, (((Set.finite_singleton _).insert _).insert _).insert _ |>.isCompact⟩,
    ⟨⟨3 / 20, by norm_num, by norm_num⟩, mem_insert _ _⟩⟩

@[simp, grind =] theorem coe_exampleMidJoinCompact :
    ((exampleMidJoinCompact : TopologicalSpace.NonemptyCompacts unitInterval) :
        Set unitInterval) = exampleMidJoinSet := by rfl

/-- Exact evaluation of $\bigcup_{a \in A} \bigcup_{b \in B} \{\sigma(a, b, 1/2)\}$ on $[0, 1]$ as
$\{3/20, 1/5, 13/20, 7/10\}$. -/
theorem iUnion_convexSubsetBicombing_half_eq_exampleMidJoinSet :
    (⋃ a ∈ (exampleSetA : Set unitInterval),
        ⋃ b ∈ (exampleSetB : Set unitInterval),
          {convexSubsetBicombing (convex_Icc (0 : ℝ) 1) a b unitHalf}) =
      exampleMidJoinSet := by
  ext x
  simp only [coe_exampleSetA, coe_exampleSetB, exampleMidJoinSet_def, mem_iUnion, exists_prop,
    mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  refine ⟨?_, ?_⟩
  · rintro ((rfl | rfl) | (rfl | rfl))
    · left; ext; norm_num [coe_convexSubsetBicombing_apply]
    · right; left; ext; norm_num [coe_convexSubsetBicombing_apply]
    · right; right; left; ext; norm_num [coe_convexSubsetBicombing_apply]
    · right; right; right; ext; norm_num [coe_convexSubsetBicombing_apply]
  · rintro (rfl | rfl | rfl | rfl)
    · left; left; ext; norm_num [coe_convexSubsetBicombing_apply]
    · left; right; ext; norm_num [coe_convexSubsetBicombing_apply]
    · right; left; ext; norm_num [coe_convexSubsetBicombing_apply]
    · right; right; ext; norm_num [coe_convexSubsetBicombing_apply]

private lemma dist_nonemptyCompacts_eq_of_bounds {K₁ K₂ : TopologicalSpace.NonemptyCompacts
    unitInterval} {r : ℝ} (hr : 0 ≤ r)
    (h1 : ∀ x ∈ (K₁ : Set unitInterval), Metric.infDist x (K₂ : Set unitInterval) ≤ r)
    (h2 : ∀ y ∈ (K₂ : Set unitInterval), Metric.infDist y (K₁ : Set unitInterval) ≤ r)
    (hge : (∃ x ∈ (K₁ : Set unitInterval), r ≤ Metric.infDist x (K₂ : Set unitInterval)) ∨
           (∃ y ∈ (K₂ : Set unitInterval), r ≤ Metric.infDist y (K₁ : Set unitInterval))) :
    dist K₁ K₂ = r := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  refine le_antisymm (Metric.hausdorffDist_le_of_infDist hr h1 h2) ?_
  rcases hge with ⟨x, hx, hrx⟩ | ⟨y, hy, hry⟩
  · exact hrx.trans (Metric.infDist_le_hausdorffDist_of_mem hx (edist_ne_top K₁ K₂))
  · rw [Metric.hausdorffDist_comm]
    exact hry.trans (Metric.infDist_le_hausdorffDist_of_mem hy (edist_ne_top K₂ K₁))

/-- Exact Hausdorff distance $d_H(A, B) = 3/5$. -/
theorem dist_exampleSetA_exampleSetB : dist exampleSetA exampleSetB = 3 / 5 := by
  refine dist_nonemptyCompacts_eq_of_bounds (by norm_num) ?_ ?_ (Or.inl ⟨1, by simp, ?_⟩)
  · rintro x (rfl | rfl) <;>
      simp only [coe_exampleSetB, infDist_pair, Subtype.dist_eq, Real.dist_eq] <;> norm_num
  · rintro y (rfl | rfl) <;>
      simp only [coe_exampleSetA, infDist_pair, Subtype.dist_eq, Real.dist_eq] <;> norm_num
  · simp only [coe_exampleSetB, infDist_pair, Subtype.dist_eq, Real.dist_eq]; norm_num

/-- Exact Hausdorff distance $d_H(A, M) = 7/20$. -/
theorem hausdorffDist_exampleSetA_exampleMidJoinSet :
    Metric.hausdorffDist (exampleSetA : Set unitInterval) exampleMidJoinSet = 7 / 20 := by
  change dist exampleSetA exampleMidJoinCompact = 7 / 20
  refine dist_nonemptyCompacts_eq_of_bounds (by norm_num) ?_ ?_
    (Or.inr ⟨⟨13 / 20, by norm_num, by norm_num⟩, by simp [exampleMidJoinSet_def], ?_⟩)
  · rintro x (rfl | rfl) <;>
      simp only [coe_exampleMidJoinCompact, exampleMidJoinSet_def, infDist_quad, Subtype.dist_eq,
        Real.dist_eq] <;> norm_num
  · rintro y (rfl | rfl | rfl | rfl) <;>
      simp only [coe_exampleSetA, infDist_pair, Subtype.dist_eq, Real.dist_eq] <;> norm_num
  · simp only [coe_exampleSetA, infDist_pair, Subtype.dist_eq, Real.dist_eq]; norm_num

/-- Exact Hausdorff distance $d_H(B, M) = 3/10$. -/
theorem hausdorffDist_exampleSetB_exampleMidJoinSet :
    Metric.hausdorffDist (exampleSetB : Set unitInterval) exampleMidJoinSet = 3 / 10 := by
  change dist exampleSetB exampleMidJoinCompact = 3 / 10
  refine dist_nonemptyCompacts_eq_of_bounds (by norm_num) ?_ ?_
    (Or.inr ⟨⟨7 / 10, by norm_num, by norm_num⟩, by simp [exampleMidJoinSet_def], ?_⟩)
  · rintro x (rfl | rfl) <;>
      simp only [coe_exampleMidJoinCompact, exampleMidJoinSet_def, infDist_quad, Subtype.dist_eq,
        Real.dist_eq] <;> norm_num
  · rintro y (rfl | rfl | rfl | rfl) <;>
      simp only [coe_exampleSetB, infDist_pair, Subtype.dist_eq, Real.dist_eq] <;> norm_num
  · simp only [coe_exampleSetB, infDist_pair, Subtype.dist_eq, Real.dist_eq]; norm_num

/-- The pairwise-midpoint set $M = \{3/20, 1/5, 13/20, 7/10\}$ is not a metric midpoint of $A$ and
$B$ in $(K([0, 1]), d_H)$. -/
theorem not_isMetricMidpoint_exampleMidJoinCompact :
    ¬ Metric.IsMetricMidpoint exampleSetA exampleMidJoinCompact exampleSetB := by
  rw [Metric.isMetricMidpoint_iff]
  rintro ⟨h1, _⟩
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_exampleMidJoinCompact,
    hausdorffDist_exampleSetA_exampleMidJoinSet, dist_exampleSetA_exampleSetB] at h1
  norm_num at h1

/-- The closed convex hull $[3/20, 7/10] \subseteq [0, 1]$ of `exampleMidJoinSet`. -/
def exampleMidJoinHullSet : Set unitInterval :=
  Set.Icc ⟨3 / 20, by norm_num, by norm_num⟩ ⟨7 / 10, by norm_num, by norm_num⟩

/-- `exampleMidJoinHullSet` packaged as an element of $K([0, 1])$. -/
def exampleMidJoinHullCompact : TopologicalSpace.NonemptyCompacts unitInterval :=
  ⟨⟨exampleMidJoinHullSet, isCompact_Icc⟩,
    Set.nonempty_Icc.2 (Subtype.mk_le_mk.2 (by norm_num))⟩

@[simp, grind =] theorem coe_exampleMidJoinHullCompact :
    ((exampleMidJoinHullCompact : TopologicalSpace.NonemptyCompacts unitInterval) :
        Set unitInterval) = exampleMidJoinHullSet := by rfl

/-- The closed $\sigma$-convex hull of `exampleMidJoinSet` on $[0, 1]$ equals $[3/20, 7/10]$. -/
theorem closedConvexHull_exampleMidJoinSet_eq :
    (convexSubsetBicombing (convex_Icc (0 : ℝ) 1)).closedConvexHull exampleMidJoinSet =
      exampleMidJoinHullSet := by
  let σ := convexSubsetBicombing (convex_Icc (0 : ℝ) 1)
  have hsub : exampleMidJoinSet ⊆ exampleMidJoinHullSet := by
    rintro x (rfl | rfl | rfl | rfl) <;>
      exact ⟨Subtype.mk_le_mk.2 (by norm_num), Subtype.mk_le_mk.2 (by norm_num)⟩
  have hconv : σ.IsConvexSet exampleMidJoinHullSet := by
    rw [isConvexSet_convexSubsetBicombing_iff]
    have himg : (Subtype.val : unitInterval → ℝ) '' exampleMidJoinHullSet =
        Set.Icc (3 / 20 : ℝ) (7 / 10) := by
      ext r; simp only [exampleMidJoinHullSet, mem_image, mem_Icc]
      exact ⟨fun ⟨x, hx, hxr⟩ ↦ hxr ▸ hx, fun hr ↦ ⟨⟨r, by linarith, by linarith⟩, hr, rfl⟩⟩
    rw [himg]; exact convex_Icc _ _
  refine Subset.antisymm (GeodesicBicombing.closedConvexHull_min hsub isClosed_Icc hconv) ?_
  intro x hx
  let p : unitInterval := ⟨3 / 20, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨7 / 10, by norm_num, by norm_num⟩
  have hp : p ∈ σ.closedConvexHull exampleMidJoinSet :=
    σ.subset_closedConvexHull _ (by simp [p, exampleMidJoinSet_def])
  have hq : q ∈ σ.closedConvexHull exampleMidJoinSet :=
    σ.subset_closedConvexHull _ (by simp [q, exampleMidJoinSet_def])
  have hx1 : (3 / 20 : ℝ) ≤ (x : ℝ) := hx.1
  have hx2 : (x : ℝ) ≤ 7 / 10 := hx.2
  let t : unitInterval := ⟨((x : ℝ) - 3 / 20) / (11 / 20), by linarith, by linarith⟩
  have hcomb : σ p q t = x := by
    ext; simp only [σ, coe_convexSubsetBicombing_apply, smul_eq_mul, p, q, t]; ring
  rw [← hcomb]
  exact GeodesicBicombing.isConvexSet_iff.1 (σ.isConvexSet_closedConvexHull _) hp hq t

/-- Even after taking the closed convex hull $[3/20, 7/10]$, the Hausdorff distance to
$A = \{0, 1\}$ is $1/2$. -/
theorem hausdorffDist_exampleSetA_exampleMidJoinHullSet :
    Metric.hausdorffDist (exampleSetA : Set unitInterval) exampleMidJoinHullSet = 1 / 2 := by
  change dist exampleSetA exampleMidJoinHullCompact = 1 / 2
  refine dist_nonemptyCompacts_eq_of_bounds (by norm_num) ?_ ?_
    (Or.inr ⟨unitHalf, ⟨Subtype.mk_le_mk.2 (by norm_num), Subtype.mk_le_mk.2 (by norm_num)⟩, ?_⟩)
  · rintro x (rfl | rfl)
    · have hp : (⟨3 / 20, by norm_num, by norm_num⟩ : unitInterval) ∈ exampleMidJoinHullSet :=
        ⟨Subtype.mk_le_mk.2 (by norm_num), Subtype.mk_le_mk.2 (by norm_num)⟩
      refine (Metric.infDist_le_dist_of_mem hp).trans ?_
      simp only [Subtype.dist_eq, Real.dist_eq]; norm_num
    · have hq : (⟨7 / 10, by norm_num, by norm_num⟩ : unitInterval) ∈ exampleMidJoinHullSet :=
        ⟨Subtype.mk_le_mk.2 (by norm_num), Subtype.mk_le_mk.2 (by norm_num)⟩
      refine (Metric.infDist_le_dist_of_mem hq).trans ?_
      simp only [Subtype.dist_eq, Real.dist_eq]; norm_num
  · intro y _
    rw [coe_exampleSetA, infDist_pair]
    change min |(y : ℝ) - 0| |(y : ℝ) - 1| ≤ 1 / 2
    rw [sub_zero, abs_of_nonneg y.2.1, abs_sub_comm, abs_of_nonneg (unitInterval.one_sub_nonneg y)]
    rcases le_total (y : ℝ) (1 - (y : ℝ)) with hle | hge
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hge]; linarith
  · simp only [coe_exampleSetA, infDist_pair, Subtype.dist_eq, Real.dist_eq]; norm_num

/-- The closed convex hull $[3/20, 7/10]$ of `exampleMidJoinSet` is also not a metric midpoint of
$A$ and $B$ in $(K([0, 1]), d_H)$. -/
theorem not_isMetricMidpoint_exampleMidJoinHullCompact :
    ¬ Metric.IsMetricMidpoint exampleSetA exampleMidJoinHullCompact exampleSetB := by
  rw [Metric.isMetricMidpoint_iff]
  rintro ⟨h1, _⟩
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_exampleMidJoinHullCompact,
    hausdorffDist_exampleSetA_exampleMidJoinHullSet, dist_exampleSetA_exampleSetB] at h1
  norm_num at h1

private lemma metricProj_pair_eq_left {X : Type*} [MetricSpace X] {x b₁ b₂ : X}
    (hlt : dist x b₁ < dist x b₂) :
    metricProj ({b₁, b₂} : Set X) x = {b₁} := by
  ext y
  rw [mem_metricProj_iff, infDist_pair, min_eq_left hlt.le, mem_insert_iff, mem_singleton_iff,
    mem_singleton_iff]
  refine ⟨?_, fun hy ↦ ⟨Or.inl hy, by rw [hy]⟩⟩
  rintro ⟨rfl | rfl, hd⟩
  · rfl
  · exact absurd hd hlt.ne'

private lemma metricProj_pair_eq_right {X : Type*} [MetricSpace X] {x b₁ b₂ : X}
    (hlt : dist x b₂ < dist x b₁) :
    metricProj ({b₁, b₂} : Set X) x = {b₂} := by
  rw [Set.pair_comm]; exact metricProj_pair_eq_left hlt

/-- Exact evaluation $\Sigma(A, B, 1/2) = \{3/20, 1/5, 7/10\}$ on $[0, 1]$. -/
theorem coe_compactHyperspaceBicombing_exampleSetA_exampleSetB_half :
    ((compactHyperspaceBicombing ⟨convexSubsetBicombing (convex_Icc (0 : ℝ) 1)⟩
        exampleSetA exampleSetB unitHalf : TopologicalSpace.NonemptyCompacts unitInterval) :
        Set unitInterval) =
      {⟨3 / 20, by norm_num, by norm_num⟩,
        ⟨1 / 5, by norm_num, by norm_num⟩,
        ⟨7 / 10, by norm_num, by norm_num⟩} := by
  rw [coe_compactHyperspaceBicombing, compactBicombingSet_def]
  let b₁ : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
  let b₂ : unitInterval := ⟨4 / 10, by norm_num, by norm_num⟩
  have hB : (exampleSetB : Set unitInterval) = {b₁, b₂} := rfl
  have hP0 : metricProj {b₁, b₂} (0 : unitInterval) = {b₁} :=
    metricProj_pair_eq_left (by simp [b₁, b₂, Subtype.dist_eq, Real.dist_eq]; norm_num)
  have hP1 : metricProj {b₁, b₂} (1 : unitInterval) = {b₂} :=
    metricProj_pair_eq_right (by simp [b₁, b₂, Subtype.dist_eq, Real.dist_eq]; norm_num)
  have hPb1 : metricProj {(0 : unitInterval), (1 : unitInterval)} b₁ = {0} :=
    metricProj_pair_eq_left (by simp [b₁, Subtype.dist_eq, Real.dist_eq]; norm_num)
  have hPb2 : metricProj {(0 : unitInterval), (1 : unitInterval)} b₂ = {0} :=
    metricProj_pair_eq_left (by simp [b₂, Subtype.dist_eq, Real.dist_eq]; norm_num)
  rw [coe_exampleSetA, hB]
  ext x
  simp only [mem_union, mem_iUnion, exists_prop, mem_insert_iff, mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, hP0, hP1, hPb1, hPb2, geodesicSlice_unitInterval_eq_singleton]
  refine ⟨?_, ?_⟩
  · rintro ((rfl | rfl) | (rfl | rfl))
    · left; ext; norm_num [b₁, coe_convexSubsetBicombing_apply]
    · right; right; ext; norm_num [b₂, coe_convexSubsetBicombing_apply]
    · left; ext; norm_num [b₁, coe_convexSubsetBicombing_apply]
    · right; left; ext; norm_num [b₂, coe_convexSubsetBicombing_apply]
  · rintro (rfl | rfl | rfl)
    · left; left; ext; norm_num [b₁, coe_convexSubsetBicombing_apply]
    · right; right; ext; norm_num [b₂, coe_convexSubsetBicombing_apply]
    · left; right; ext; norm_num [b₂, coe_convexSubsetBicombing_apply]

/-- Exact evaluation $\Sigma(A, C, 1/2) = \{1/20, 4/5\}$ on $[0, 1]$. -/
theorem coe_compactHyperspaceBicombing_exampleSetA_exampleSetC_half :
    ((compactHyperspaceBicombing ⟨convexSubsetBicombing (convex_Icc (0 : ℝ) 1)⟩
        exampleSetA exampleSetC unitHalf : TopologicalSpace.NonemptyCompacts unitInterval) :
        Set unitInterval) =
      {⟨1 / 20, by norm_num, by norm_num⟩, ⟨4 / 5, by norm_num, by norm_num⟩} := by
  rw [coe_compactHyperspaceBicombing, compactBicombingSet_def]
  let c₁ : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
  let c₂ : unitInterval := ⟨3 / 5, by norm_num, by norm_num⟩
  have hC : (exampleSetC : Set unitInterval) = {c₁, c₂} := rfl
  have hP0 : metricProj {c₁, c₂} (0 : unitInterval) = {c₁} :=
    metricProj_pair_eq_left (by simp [c₁, c₂, Subtype.dist_eq, Real.dist_eq]; norm_num)
  have hP1 : metricProj {c₁, c₂} (1 : unitInterval) = {c₂} :=
    metricProj_pair_eq_right (by simp [c₁, c₂, Subtype.dist_eq, Real.dist_eq]; norm_num)
  have hPc1 : metricProj {(0 : unitInterval), (1 : unitInterval)} c₁ = {0} :=
    metricProj_pair_eq_left (by simp [c₁, Subtype.dist_eq, Real.dist_eq]; norm_num)
  have hPc2 : metricProj {(0 : unitInterval), (1 : unitInterval)} c₂ = {1} :=
    metricProj_pair_eq_right (by simp [c₂, Subtype.dist_eq, Real.dist_eq]; norm_num)
  rw [coe_exampleSetA, hC]
  ext x
  simp only [mem_union, mem_iUnion, exists_prop, mem_insert_iff, mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left, hP0, hP1, hPc1, hPc2, geodesicSlice_unitInterval_eq_singleton]
  refine ⟨?_, ?_⟩
  · rintro ((rfl | rfl) | (rfl | rfl))
    · left; ext; norm_num [c₁, coe_convexSubsetBicombing_apply]
    · right; ext; norm_num [c₂, coe_convexSubsetBicombing_apply]
    · left; ext; norm_num [c₁, coe_convexSubsetBicombing_apply]
    · right; ext; norm_num [c₂, coe_convexSubsetBicombing_apply]
  · rintro (rfl | rfl)
    · left; left; ext; norm_num [c₁, coe_convexSubsetBicombing_apply]
    · left; right; ext; norm_num [c₂, coe_convexSubsetBicombing_apply]

/-- Exact Hausdorff distance $d_H(\Sigma(A, B, 1/2), \Sigma(A, C, 1/2)) = 3/20$. -/
theorem dist_compactHyperspaceBicombing_exampleSetA_half :
    dist
      (compactHyperspaceBicombing ⟨convexSubsetBicombing (convex_Icc (0 : ℝ) 1)⟩
        exampleSetA exampleSetB unitHalf)
      (compactHyperspaceBicombing ⟨convexSubsetBicombing (convex_Icc (0 : ℝ) 1)⟩
        exampleSetA exampleSetC unitHalf) = 3 / 20 := by
  refine dist_nonemptyCompacts_eq_of_bounds (by norm_num) ?_ ?_
    (Or.inl ⟨⟨1 / 5, by norm_num, by norm_num⟩, ?_, ?_⟩)
  · rw [coe_compactHyperspaceBicombing_exampleSetA_exampleSetB_half,
      coe_compactHyperspaceBicombing_exampleSetA_exampleSetC_half]
    rintro x (rfl | rfl | rfl) <;>
      simp only [infDist_pair, Subtype.dist_eq, Real.dist_eq] <;> norm_num
  · rw [coe_compactHyperspaceBicombing_exampleSetA_exampleSetB_half,
      coe_compactHyperspaceBicombing_exampleSetA_exampleSetC_half]
    rintro y (rfl | rfl) <;>
      simp only [infDist_triple, Subtype.dist_eq, Real.dist_eq] <;> norm_num
  · rw [coe_compactHyperspaceBicombing_exampleSetA_exampleSetB_half]; simp
  · rw [coe_compactHyperspaceBicombing_exampleSetA_exampleSetC_half]
    simp only [infDist_pair, Subtype.dist_eq, Real.dist_eq]; norm_num

/-- Exact Hausdorff distance $d_H(B, C) = 1/5$. -/
theorem dist_exampleSetB_exampleSetC : dist exampleSetB exampleSetC = 1 / 5 := by
  refine dist_nonemptyCompacts_eq_of_bounds (by norm_num) ?_ ?_
    (Or.inl ⟨⟨3 / 10, by norm_num, by norm_num⟩, by simp, ?_⟩)
  · rintro x (rfl | rfl) <;>
      simp only [coe_exampleSetC, infDist_pair, Subtype.dist_eq, Real.dist_eq] <;> norm_num
  · rintro y (rfl | rfl) <;>
      simp only [coe_exampleSetB, infDist_pair, Subtype.dist_eq, Real.dist_eq] <;> norm_num
  · simp only [coe_exampleSetC, infDist_pair, Subtype.dist_eq, Real.dist_eq]; norm_num

/-- Strict conicality violation $\frac{1}{2}\,d_H(B, C) < d_H(\Sigma(A, B, 1/2), \Sigma(A, C, 1/2))$
on $[0, 1]$. -/
theorem half_dist_exampleSetB_exampleSetC_lt :
    (1 / 2 : ℝ) * dist exampleSetB exampleSetC <
      dist
        (compactHyperspaceBicombing ⟨convexSubsetBicombing (convex_Icc (0 : ℝ) 1)⟩
          exampleSetA exampleSetB unitHalf)
        (compactHyperspaceBicombing ⟨convexSubsetBicombing (convex_Icc (0 : ℝ) 1)⟩
          exampleSetA exampleSetC unitHalf) := by
  rw [dist_exampleSetB_exampleSetC, dist_compactHyperspaceBicombing_exampleSetA_half]
  norm_num

/-- The compact-hyperspace geodesic bicombing $\Sigma$ on $K([0, 1])$ is not conical, even though
$[0, 1]$ is equipped with its consistent convex linear bicombing. -/
theorem not_isConical_compactHyperspaceBicombing_unitInterval :
    ¬ (compactHyperspaceBicombing ⟨convexSubsetBicombing (convex_Icc (0 : ℝ) 1)⟩).IsConical := by
  intro hcon
  have hle := GeodesicBicombing.isConical_iff.1 hcon
    exampleSetA exampleSetB exampleSetA exampleSetC unitHalf
  rw [dist_self, mul_zero, zero_add] at hle
  change dist _ _ ≤ (1 / 2 : ℝ) * dist exampleSetB exampleSetC at hle
  linarith [half_dist_exampleSetB_exampleSetC_lt]

end UnitIntervalExamples

end Papers.arxiv_2106_12681
