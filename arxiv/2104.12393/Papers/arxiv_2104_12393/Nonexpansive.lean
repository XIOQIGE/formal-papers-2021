module

public import PaperLib.Topology.FixedPoint.BeadSpace
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Papers.arxiv_2104_12393.Contractions

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Nonexpansive Mappings on Bead Spaces

This module formalizes Lim's 1974 fixed-point theorem from the introduction (``) and
all of Section 2 ("Nonexpansive mappings", ``) of Lech Pasicki's preprint
*Contractions, inwardness, tool theorems* (`arXiv:2104.12393v1`).

Specifically, we formalize:
- Lim's fixed-point theorem (`exists_fixedPt_lim_th03`) for compact-valued Hausdorff-nonexpansive
  correspondences on nonempty bounded closed convex subsets of uniformly convex Banach spaces;
- Pasicki's bead spaces (`IsBeadSpace`), their characterization in real normed spaces via
  uniform convexity (`isBeadSpace_iff_uniformConvexSpace`), and convexity inheritance
  (`convex_isBeadSpace`);
- asymptotic radii and centers for set families and sequences (`familyRadius`, `familyCenter`,
  `seqRadius`, `seqCenter`), Goebel's regular sequences (`IsRegularSeq`), and Pasicki's
  almost-convergent sequences (`IsAlmostConvergentSeq`);
- Pasicki's asymptotic-center conditions (`IsLimsupInfDistLe` for `\eqref{co10}`,
  `IsPointwiseInfDistLe` for `\eqref{co11}`, and `IsSubsetCthickeningAt` for `\eqref{co12}`)
  together with their implication chain from Hausdorff nonexpansivity;
- Pasicki's multivalued fixed-point theorems on bead spaces
  (`mem_of_isRegularSeq_limsup_infDist_le`,
  `exists_isRegularSeq_approx_center_of_isDistShrinkStep`,
  `mem_of_isRegularSeq_isPointwiseInfDistLe`,
  `exists_fixedPt_of_isDistShrinkStep_of_isSubsetCthickeningAt`,
  `exists_fixedPt_of_isCompactValued_of_isDistShrinkStep`,
  `exists_fixedPt_of_isHausdorffNonexpansiveMap_of_tendsto_infDist_zero`, and
  `exists_fixedPt_of_isHausdorffNonexpansiveMap_of_isDistShrinkStep`);
- Remark 2.8 on nearest-point selectors (`exists_nearest_selection`), Problem 2.9 on approximate
  fixed-point sequences for bounded nonexpansive correspondences in complete bead spaces
  (`BeadNonexpansiveApproxFixedPtProperty` and
  `exists_fixedPt_of_beadNonexpansiveApproxFixedPtProperty`), and a non-degenerate multivalued
  witness on $[-1, 1]$ jointly satisfying the hypotheses of Theorems 2.5–2.7.

## Main declarations

- `Papers.arxiv_2104_12393.exists_fixedPt_lim_th03`: Lim's 1974 fixed-point theorem
  (``).
- `Papers.arxiv_2104_12393.IsBeadSpace`, `Papers.arxiv_2104_12393.convex_isBeadSpace`,
  `Papers.arxiv_2104_12393.isBeadSpace_iff_uniformConvexSpace`: bead spaces (``).
- `Papers.arxiv_2104_12393.familyRadius`, `Papers.arxiv_2104_12393.familyCenter`,
  `Papers.arxiv_2104_12393.seqRadius`, `Papers.arxiv_2104_12393.seqCenter`,
  `Papers.arxiv_2104_12393.IsRegularSeq`, `Papers.arxiv_2104_12393.IsAlmostConvergentSeq`:
  asymptotic centers, regular sequences, and almost-convergent sequences (``).
- `Papers.arxiv_2104_12393.IsLimsupInfDistLe`, `Papers.arxiv_2104_12393.IsPointwiseInfDistLe`,
  `Papers.arxiv_2104_12393.IsSubsetCthickeningAt`: conditions `\eqref{co10}`, `\eqref{co11}`, and
  `\eqref{co12}` and their bridges.
- `Papers.arxiv_2104_12393.mem_of_isRegularSeq_limsup_infDist_le`,
  `Papers.arxiv_2104_12393.exists_isRegularSeq_approx_center_of_isDistShrinkStep`,
  `Papers.arxiv_2104_12393.mem_of_isRegularSeq_isPointwiseInfDistLe`,
  `Papers.arxiv_2104_12393.exists_fixedPt_of_isDistShrinkStep_of_isSubsetCthickeningAt`,
  `Papers.arxiv_2104_12393.exists_fixedPt_of_isCompactValued_of_isDistShrinkStep`,
  `Papers.arxiv_2104_12393.exists_fixedPt_of_isHausdorffNonexpansiveMap_of_tendsto_infDist_zero`,
  `Papers.arxiv_2104_12393.exists_fixedPt_of_isHausdorffNonexpansiveMap_of_isDistShrinkStep`:
  Theorems 2.3–2.7.
- `Papers.arxiv_2104_12393.exists_nearest_selection`,
  `Papers.arxiv_2104_12393.BeadNonexpansiveApproxFixedPtProperty`,
  `Papers.arxiv_2104_12393.exists_fixedPt_of_beadNonexpansiveApproxFixedPtProperty`,
  `Papers.arxiv_2104_12393.halfAbsIntervalMap`: Remark 2.8, Problem 2.9, and concrete witness.

## Source correspondence

- Source: `main.tex` (`arXiv:2104.12393v1`, CC0 1.0).
- ``: `Papers.arxiv_2104_12393.exists_fixedPt_lim_th03`.
- ``, `\eqref{co8}`: `Papers.arxiv_2104_12393.IsBeadSpace`,
  `Papers.arxiv_2104_12393.isBeadSpace_iff`, `Papers.arxiv_2104_12393.convex_isBeadSpace`,
  `Papers.arxiv_2104_12393.isBeadSpace_iff_uniformConvexSpace`.
- ``, `\eqref{co9}`: `Papers.arxiv_2104_12393.familyRadius`,
  `Papers.arxiv_2104_12393.familyCenter`, `Papers.arxiv_2104_12393.seqRadius`,
  `Papers.arxiv_2104_12393.seqCenter`, `Papers.arxiv_2104_12393.IsRegularSeq`,
  `Papers.arxiv_2104_12393.IsAlmostConvergentSeq`,
  `Papers.arxiv_2104_12393.subsingleton_familyCenter`,
  `Papers.arxiv_2104_12393.existsUnique_mem_familyCenter`,
  `Papers.arxiv_2104_12393.subsingleton_seqCenter`,
  `Papers.arxiv_2104_12393.existsUnique_mem_seqCenter`,
  `Papers.arxiv_2104_12393.exists_isRegularSeq_subseq`,
  `Papers.arxiv_2104_12393.IsRegularSeq.isAlmostConvergentSeq`.
- ``, `\eqref{co10}`: `Papers.arxiv_2104_12393.IsLimsupInfDistLe`,
  `Papers.arxiv_2104_12393.mem_of_isRegularSeq_limsup_infDist_le`.
- `\eqref{co11}`: `Papers.arxiv_2104_12393.IsPointwiseInfDistLe`,
  `Papers.arxiv_2104_12393.IsPointwiseInfDistLe.isLimsupInfDistLe`.
- `\eqref{co12}`: `Papers.arxiv_2104_12393.IsSubsetCthickeningAt`,
  `Papers.arxiv_2104_12393.IsSubsetCthickeningAt.isPointwiseInfDistLe`,
  `Papers.arxiv_2104_12393.IsHausdorffNonexpansiveMap.isSubsetCthickeningAt`.
- ``:
  `Papers.arxiv_2104_12393.exists_isRegularSeq_approx_center_of_isDistShrinkStep`,
  `Papers.arxiv_2104_12393.mem_of_isRegularSeq_isPointwiseInfDistLe`.
- ``:
  `Papers.arxiv_2104_12393.exists_fixedPt_of_isDistShrinkStep_of_isSubsetCthickeningAt`.
- ``: `Papers.arxiv_2104_12393.exists_fixedPt_of_isCompactValued_of_isDistShrinkStep`.
- ``:
  `Papers.arxiv_2104_12393.exists_fixedPt_of_isHausdorffNonexpansiveMap_of_tendsto_infDist_zero`,
  `Papers.arxiv_2104_12393.exists_fixedPt_of_isHausdorffNonexpansiveMap_of_isDistShrinkStep`.
- ``: `Papers.arxiv_2104_12393.exists_nearest_selection`,
  `Papers.arxiv_2104_12393.exists_nearest_selection_of_isCompactValued`.
- ``: `Papers.arxiv_2104_12393.BeadNonexpansiveApproxFixedPtProperty`,
  `Papers.arxiv_2104_12393.exists_fixedPt_of_beadNonexpansiveApproxFixedPtProperty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_12393

open Filter Metric Set
open scoped Topology

/-! ### Introduction: Lim's Fixed-Point Theorem (``) -/

section LimTheorem

/-- Lim's fixed-point theorem: let $X$ be a nonempty, bounded, closed, convex subset of a
uniformly convex Banach space $E$, and let $F : X \to 2^X$ be a Hausdorff-nonexpansive mapping
with compact nonempty values. Then $F$ has a fixed point $x \in F(x)$. -/
theorem exists_fixedPt_lim_th03 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] [CompleteSpace E] {X : Set E} (hne : X.Nonempty)
    (hbdd : Bornology.IsBounded X) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {F : X → Set X} (hF : IsCompactValued F) (hnonexp : IsHausdorffNonexpansiveMap F) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x :=
  Metric.exists_fixedPt_lim hne hbdd hclosed hconv hF fun x y ↦ hnonexp.hausdorffDist_le x y

end LimTheorem

/-! ### Bead Spaces (``) -/

section BeadSpaces

/-- A pseudometric space $(X, d)$ is a *bead space* if for every
$r > 0$ and $\beta > 0$ there exists $\delta > 0$ such that for all $x, y \in X$ with
$d(x, y) \ge \beta$ there exists $z \in X$ with
$B(x, r + \delta) \cap B(y, r + \delta) \subseteq B(z, r - \delta)$. -/
abbrev IsBeadSpace := Metric.IsBeadSpace

/-- Ball-intersection characterization of `Metric.IsBeadSpace`. -/
theorem isBeadSpace_iff {X : Type*} [PseudoMetricSpace X] :
    IsBeadSpace X ↔
      ∀ r > 0, ∀ β > 0, ∃ δ > 0,
        ∀ x y : X, β ≤ dist x y → ∃ z : X, ball x (r + δ) ∩ ball y (r + δ) ⊆ ball z (r - δ) :=
  Metric.isBeadSpace_iff

/-- Every convex subset of a uniformly convex real normed space is a bead space. -/
theorem convex_isBeadSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {C : Set E} (hC : Convex ℝ C) : IsBeadSpace C :=
  hC.isBeadSpace

/-- A real normed space is a bead space if and only if it is uniformly convex. -/
theorem isBeadSpace_iff_uniformConvexSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : IsBeadSpace E ↔ UniformConvexSpace E := by
  refine ⟨fun hbead ↦ ⟨fun ε hε ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨δ, hδ, hsub⟩ :=
    (Metric.isBeadSpace_iff_closedBall.mp hbead) 1 zero_lt_one ε hε
  refine ⟨2 * δ, by positivity, fun x hx y hy hxy ↦ ?_⟩
  have hdist : ε ≤ dist x y := by rwa [dist_eq_norm]
  obtain ⟨z, hz⟩ := hsub x y hdist
  have h0_mem : (0 : E) ∈ closedBall x (1 + δ) ∩ closedBall y (1 + δ) := by
    refine ⟨?_, ?_⟩ <;> rw [mem_closedBall, dist_zero_left]
    · linarith [hx]
    · linarith [hy]
  have hxy_mem : x + y ∈ closedBall x (1 + δ) ∩ closedBall y (1 + δ) := by
    refine ⟨?_, ?_⟩ <;> rw [mem_closedBall, dist_eq_norm]
    · have : x + y - x = y := add_sub_cancel_left x y
      rw [this, hy]
      linarith
    · have : x + y - y = x := add_sub_cancel_right x y
      rw [this, hx]
      linarith
  have hz0 : ‖z‖ ≤ 1 - δ := by
    have h0 := mem_closedBall.mp (hz h0_mem)
    rwa [dist_zero_left] at h0
  have hzxy : ‖(x + y) - z‖ ≤ 1 - δ := by
    have h1 := mem_closedBall.mp (hz hxy_mem)
    rwa [dist_eq_norm] at h1
  calc
    ‖x + y‖ = ‖((x + y) - z) + z‖ := by abel_nf
    _ ≤ ‖(x + y) - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ (1 - δ) + (1 - δ) := add_le_add hzxy hz0
    _ = 2 - 2 * δ := by ring

end BeadSpaces

/-! ### Asymptotic Radii, Centers, and Regular Sequences (``) -/

section AsymptoticCenters

/-- Asymptotic radius $r(\mathcal{A})$ of a family of subsets. -/
noncomputable abbrev familyRadius := @Metric.familyRadius

/-- Asymptotic center $c(\mathcal{A})$ of a family of subsets. -/
abbrev familyCenter := @Metric.familyCenter

/-- Asymptotic radius $r((x_n)_{n \in \mathbb{N}})$ of a sequence. -/
noncomputable abbrev seqRadius := @Metric.seqRadius

/-- Asymptotic center $c((x_n)_{n \in \mathbb{N}})$ of a sequence. -/
abbrev seqCenter := @Metric.seqCenter

/-- Goebel regularity of a bounded sequence: every subsequence has the same asymptotic radius
as the original sequence. -/
abbrev IsRegularSeq := @Metric.IsRegularSeq

/-- Almost convergence of a regular sequence: every subsequence has the same asymptotic center
as the original sequence. -/
abbrev IsAlmostConvergentSeq := @Metric.IsAlmostConvergentSeq

/-- In a metric bead space, the asymptotic center of any downward-directed nonempty family of
nonempty bounded sets has at most one point. -/
theorem subsingleton_familyCenter {X : Type*} [MetricSpace X] [IsBeadSpace X]
    {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Nonempty)
    (hmem : ∀ A ∈ 𝒜, A.Nonempty ∧ Bornology.IsBounded A) (hdir : DirectedOn (· ⊇ ·) 𝒜) :
    (familyCenter 𝒜).Subsingleton :=
  Metric.subsingleton_familyCenter h𝒜 hmem hdir

/-- In a complete metric bead space, every downward-directed nonempty family of nonempty bounded
sets admits a unique central point. -/
theorem existsUnique_mem_familyCenter {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsBeadSpace X] {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Nonempty)
    (hmem : ∀ A ∈ 𝒜, A.Nonempty ∧ Bornology.IsBounded A) (hdir : DirectedOn (· ⊇ ·) 𝒜) :
    ∃! x : X, x ∈ familyCenter 𝒜 :=
  Metric.existsUnique_mem_familyCenter h𝒜 hmem hdir

/-- In a metric bead space, the asymptotic center of a bounded sequence has at most one point. -/
theorem subsingleton_seqCenter {X : Type*} [MetricSpace X] [IsBeadSpace X] {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) : (seqCenter u).Subsingleton :=
  Metric.subsingleton_seqCenter hu

/-- In a complete metric bead space, every bounded sequence admits a unique asymptotic center. -/
theorem existsUnique_mem_seqCenter {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsBeadSpace X] {u : ℕ → X} (hu : Bornology.IsBounded (Set.range u)) :
    ∃! x : X, x ∈ seqCenter u :=
  Metric.existsUnique_mem_seqCenter hu

/-- Goebel's regular subsequence lemma: every bounded sequence in a pseudometric space admits a
regular subsequence. -/
theorem exists_isRegularSeq_subseq {X : Type*} [PseudoMetricSpace X] {u : ℕ → X}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsRegularSeq (u ∘ φ) :=
  Metric.exists_isRegularSeq_subseq hu

/-- Pasicki's almost-convergence lemma: every regular sequence in a metric bead space is almost
convergent. -/
theorem IsRegularSeq.isAlmostConvergentSeq {X : Type*} [MetricSpace X] [IsBeadSpace X]
    {u : ℕ → X} (hu : IsRegularSeq u) : IsAlmostConvergentSeq u :=
  Metric.IsRegularSeq.isAlmostConvergentSeq hu

end AsymptoticCenters

/-! ### Asymptotic Conditions `\eqref{co10}`, `\eqref{co11}`, `\eqref{co12}` and Bridges -/

section AsymptoticConditions

variable {X : Type*} [PseudoMetricSpace X]

/-- Limsup asymptotic infimum-distance inequality:
$\limsup_{n \to \infty} d(F(x), y_n) \le \limsup_{n \to \infty} d(x, x_n)$. -/
def IsLimsupInfDistLe (F : X → Set X) (u v : ℕ → X) (x : X) : Prop :=
  Filter.limsup (fun n ↦ infDist (v n) (F x)) atTop ≤
    Filter.limsup (fun n ↦ dist x (u n)) atTop

/-- Definitional unfolding of `IsLimsupInfDistLe`. -/
lemma isLimsupInfDistLe_def (F : X → Set X) (u v : ℕ → X) (x : X) :
    IsLimsupInfDistLe F u v x =
      (Filter.limsup (fun n ↦ infDist (v n) (F x)) atTop ≤
        Filter.limsup (fun n ↦ dist x (u n)) atTop) :=
  rfl

/-- Unfolding characterization of `IsLimsupInfDistLe`. -/
@[simp, grind =]
lemma isLimsupInfDistLe_iff {F : X → Set X} {u v : ℕ → X} {x : X} :
    IsLimsupInfDistLe F u v x ↔
      Filter.limsup (fun n ↦ infDist (v n) (F x)) atTop ≤
        Filter.limsup (fun n ↦ dist x (u n)) atTop :=
  Iff.rfl

/-- Pointwise infimum-distance inequality: $d(F(x), y_n) \le d(x, x_n)$ for all
$n \in \mathbb{N}$. -/
def IsPointwiseInfDistLe (F : X → Set X) (u v : ℕ → X) (x : X) : Prop :=
  ∀ n : ℕ, infDist (v n) (F x) ≤ dist x (u n)

/-- Definitional unfolding of `IsPointwiseInfDistLe`. -/
lemma isPointwiseInfDistLe_def (F : X → Set X) (u v : ℕ → X) (x : X) :
    IsPointwiseInfDistLe F u v x = (∀ n : ℕ, infDist (v n) (F x) ≤ dist x (u n)) :=
  rfl

/-- Unfolding characterization of `IsPointwiseInfDistLe`. -/
@[simp, grind =]
lemma isPointwiseInfDistLe_iff {F : X → Set X} {u v : ℕ → X} {x : X} :
    IsPointwiseInfDistLe F u v x ↔ ∀ n : ℕ, infDist (v n) (F x) ≤ dist x (u n) :=
  Iff.rfl

/-- Closed-thickening inclusion: $F(x_n) \subseteq \overline{B}(F(x), d(x, x_n))$ for all
$n \in \mathbb{N}$. -/
def IsSubsetCthickeningAt (F : X → Set X) (u : ℕ → X) (x : X) : Prop :=
  ∀ n : ℕ, F (u n) ⊆ Metric.cthickening (dist x (u n)) (F x)

/-- Definitional unfolding of `IsSubsetCthickeningAt`. -/
lemma isSubsetCthickeningAt_def (F : X → Set X) (u : ℕ → X) (x : X) :
    IsSubsetCthickeningAt F u x =
      (∀ n : ℕ, F (u n) ⊆ Metric.cthickening (dist x (u n)) (F x)) :=
  rfl

/-- Unfolding characterization of `IsSubsetCthickeningAt`. -/
@[simp, grind =]
lemma isSubsetCthickeningAt_iff {F : X → Set X} {u : ℕ → X} {x : X} :
    IsSubsetCthickeningAt F u x ↔
      ∀ n : ℕ, F (u n) ⊆ Metric.cthickening (dist x (u n)) (F x) :=
  Iff.rfl

/-- If $F(x)$ is nonempty, $y_n \in F(x_n)$ for all $n$, and
$F(x_n) \subseteq \overline{B}(F(x), d(x, x_n))$, then $d(F(x), y_n) \le d(x, x_n)$. -/
theorem IsSubsetCthickeningAt.isPointwiseInfDistLe {F : X → Set X} {u v : ℕ → X} {x : X}
    (hne : (F x).Nonempty) (hv : ∀ n, v n ∈ F (u n))
    (h12 : IsSubsetCthickeningAt F u x) : IsPointwiseInfDistLe F u v x := fun n ↦
  (TauCeti.mem_cthickening_iff_infDist_le hne dist_nonneg).mp (h12 n (hv n))

/-- For any bounded sequence $(x_n)$, pointwise bounds $d(F(x), y_n) \le d(x, x_n)$ imply
$\limsup_{n \to \infty} d(F(x), y_n) \le \limsup_{n \to \infty} d(x, x_n)$. -/
theorem IsPointwiseInfDistLe.isLimsupInfDistLe {F : X → Set X} {u v : ℕ → X} {x : X}
    (hu : Bornology.IsBounded (Set.range u)) (h11 : IsPointwiseInfDistLe F u v x) :
    IsLimsupInfDistLe F u v x := by
  have hcobb : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ infDist (v n) (F x)) :=
    (isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
      (Eventually.of_forall fun _ ↦ infDist_nonneg)).isCoboundedUnder_le
  have hbdd_dist : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist x (u n)) := by
    obtain ⟨R, hR⟩ := hu.subset_ball x
    exact isBoundedUnder_of ⟨R, fun n ↦ (mem_ball'.mp (hR ⟨n, rfl⟩)).le⟩
  exact limsup_le_limsup (Eventually.of_forall h11) hcobb hbdd_dist

/-- Every Hausdorff-nonexpansive correspondence satisfies the closed-thickening inclusion along
any sequence $(x_n)$ and point $x$. -/
theorem IsHausdorffNonexpansiveMap.isSubsetCthickeningAt {F : X → Set X}
    (hF : IsHausdorffNonexpansiveMap F) (u : ℕ → X) (x : X) :
    IsSubsetCthickeningAt F u x := by
  intro n y hy
  refine (TauCeti.mem_cthickening_iff_infDist_le (hF.nonempty x) dist_nonneg).mpr ?_
  calc
    infDist y (F x) ≤ hausdorffDist (F (u n)) (F x) :=
      infDist_le_hausdorffDist_of_mem hy (hF.hausdorffEDist_ne_top (u n) x)
    _ ≤ dist (u n) x := hF.hausdorffDist_le (u n) x
    _ = dist x (u n) := dist_comm (u n) x

end AsymptoticConditions

/-! ### Nonexpansive Fixed-Point Theorems on Bead Spaces (``–``) -/

section BeadFixedPointTheorems

/-- Let $(X, d)$ be a bead space and $F : X \to 2^X$ a mapping. If $(x_n)_{n \in \mathbb{N}}$
is a regular sequence with center $x \in c((x_n))$, $(y_n)_{n \in \mathbb{N}}$ satisfies
$\lim_{n \to \infty} d(y_n, x_n) = 0$ and `IsLimsupInfDistLe F u v x`, and $F(x)$ is compact
and nonempty, then $x \in F(x)$. *(Theorem 2.3 in `main.tex:362` also assumes $y_n \in F(x_n)$,
which is unused in the proof and omitted here as a mild generalization.)* -/
theorem mem_of_isRegularSeq_limsup_infDist_le {X : Type*} [MetricSpace X] [IsBeadSpace X]
    {F : X → Set X} {u v : ℕ → X} {x : X} (hne : (F x).Nonempty) (hu : IsRegularSeq u)
    (hx : x ∈ seqCenter u) (hvu : Tendsto (fun n ↦ dist (v n) (u n)) atTop (𝓝 0))
    (h10 : IsLimsupInfDistLe F u v x) (hcomp : IsCompact (F x)) :
    x ∈ F x :=
  Metric.mem_of_isRegularSeq_of_limsup_infDist_le hne hu hx hvu h10 hcomp

/-- On a nonempty complete bead space, every bounded nonempty-valued correspondence
$F : X \to 2^X$ satisfying `IsDistShrinkStep α F` for some $\alpha < 1$ admits a regular
sequence $(x_n)_{n \in \mathbb{N}}$ with asymptotic center $x \in c((x_n))$ and a sequence
$(y_n)_{n \in \mathbb{N}}$ with $y_n \in F(x_n)$, $\lim_{n \to \infty} d(x_n, F(x_n)) = 0$, and
$\lim_{n \to \infty} d(y_n, x_n) = 0$. -/
theorem exists_isRegularSeq_approx_center_of_isDistShrinkStep {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] [IsBeadSpace X] {F : X → Set X}
    (hne : ∀ z, (F z).Nonempty) (hbdd : Bornology.IsBounded (⋃ z, F z))
    {α : ℝ} (hα : α < 1) (hstep : IsDistShrinkStep α F) :
    ∃ (u v : ℕ → X) (x : X), IsRegularSeq u ∧ x ∈ seqCenter u ∧
      (∀ n, v n ∈ F (u n)) ∧
      Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (v n) (u n)) atTop (𝓝 0) := by
  obtain ⟨u₀, hu₀⟩ := exists_tendsto_infDist_zero_of_isDistShrinkStep hα hstep
  obtain ⟨v₀, hv₀_mem, hv₀_dist⟩ := exists_approx_seq_of_tendsto_infDist_zero hne hu₀
  have hu₀_bdd : Bornology.IsBounded (Set.range u₀) := by
    obtain ⟨R, hR⟩ := hbdd.subset_ball (v₀ 0)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv₀_dist 1 zero_lt_one
    have hfin_bdd : Bornology.IsBounded (u₀ '' {k : ℕ | k < N}) :=
      ((Set.finite_lt_nat N).image u₀).isBounded
    refine (hfin_bdd.union (isBounded_ball (x := v₀ 0) (r := max R 0 + 1))).subset ?_
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N
    · exact Or.inl ⟨n, hn, rfl⟩
    · refine Or.inr ?_
      have hdist_vu : dist (v₀ n) (u₀ n) < 1 := by
        have hlt := hN n (Nat.le_of_not_lt hn)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
      have hv_ball : dist (v₀ n) (v₀ 0) < R :=
        mem_ball.mp (hR (Set.mem_iUnion.mpr ⟨u₀ n, hv₀_mem n⟩))
      rw [mem_ball]
      calc
        dist (u₀ n) (v₀ 0) ≤ dist (u₀ n) (v₀ n) + dist (v₀ n) (v₀ 0) :=
          dist_triangle (u₀ n) (v₀ n) (v₀ 0)
        _ = dist (v₀ n) (u₀ n) + dist (v₀ n) (v₀ 0) := by rw [dist_comm]
        _ < 1 + R := add_lt_add hdist_vu hv_ball
        _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
  obtain ⟨φ, hφ, hu_reg⟩ := exists_isRegularSeq_subseq hu₀_bdd
  obtain ⟨x, hx, _⟩ := existsUnique_mem_seqCenter hu_reg.isBounded
  exact ⟨u₀ ∘ φ, v₀ ∘ φ, x, hu_reg, hx, fun n ↦ hv₀_mem (φ n),
    hu₀.comp hφ.tendsto_atTop, hv₀_dist.comp hφ.tendsto_atTop⟩

/-- Let $(X, d)$ be a bead space and $F : X \to 2^X$ a mapping. If $(x_n)_{n \in \mathbb{N}}$
is a regular sequence with center $x \in c((x_n))$, $(y_n)_{n \in \mathbb{N}}$ satisfies
$\lim_{n \to \infty} d(y_n, x_n) = 0$ and `IsPointwiseInfDistLe F u v x`, and $F(x)$ is compact
and nonempty, then $x \in F(x)$. *(Theorem 2.4 in `main.tex:399-403` assumes completeness,
boundedness of $F$, `IsDistShrinkStep α F` with $\alpha < 1$, and $y_n \in F(x_n)$ only to
ensure that such sequences $(x_n), (y_n)$ and asymptotic center $x \in c((x_n))$ exist;
omitting them generalizes the implication.)* -/
theorem mem_of_isRegularSeq_isPointwiseInfDistLe {X : Type*} [MetricSpace X] [IsBeadSpace X]
    {F : X → Set X} {u v : ℕ → X} {x : X} (hne : (F x).Nonempty) (hu : IsRegularSeq u)
    (hx : x ∈ seqCenter u) (hvu : Tendsto (fun n ↦ dist (v n) (u n)) atTop (𝓝 0))
    (h11 : IsPointwiseInfDistLe F u v x) (hcomp : IsCompact (F x)) :
    x ∈ F x :=
  mem_of_isRegularSeq_limsup_infDist_le hne hu hx hvu
    (h11.isLimsupInfDistLe hu.isBounded) hcomp

/-- Let $(X, d)$ be a complete bead space and $F : X \to 2^X$ a bounded mapping satisfying
`IsDistShrinkStep α F` for some $\alpha < 1$. If for the center $\{x\}$ of every regular
sequence $(x_n)_{n \in \mathbb{N}}$ with $\lim_{n \to \infty} d(x_n, F(x_n)) = 0$ the set
$F(x)$ is compact and `IsSubsetCthickeningAt F u x` holds, then $F$ has a fixed point
$x \in F(x)$. -/
theorem exists_fixedPt_of_isDistShrinkStep_of_isSubsetCthickeningAt {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] [IsBeadSpace X] {F : X → Set X}
    (hne : ∀ z, (F z).Nonempty) (hbdd : Bornology.IsBounded (⋃ z, F z))
    {α : ℝ} (hα : α < 1) (hstep : IsDistShrinkStep α F)
    (hcenter : ∀ (u : ℕ → X), IsRegularSeq u →
      Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) →
      ∀ x ∈ seqCenter u, IsCompact (F x) ∧ IsSubsetCthickeningAt F u x) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x := by
  obtain ⟨u, v, x, hu_reg, hx, hv_mem, hu_tend, hvu⟩ :=
    exists_isRegularSeq_approx_center_of_isDistShrinkStep hne hbdd hα hstep
  obtain ⟨hcomp, h12⟩ := hcenter u hu_reg hu_tend x hx
  exact ⟨x, mem_of_isRegularSeq_isPointwiseInfDistLe (hne x) hu_reg hx hvu
    (h12.isPointwiseInfDistLe (hne x) hv_mem) hcomp⟩

/-- On a complete metric bead space, if $F : X \to 2^X$ is bounded, compact-valued, and
satisfies `IsDistShrinkStep α F` for some $\alpha < 1$, and `IsSubsetCthickeningAt F u x` holds
at the center $\{x\}$ of every regular sequence $(x_n)$ with
$\lim_{n \to \infty} d(x_n, F(x_n)) = 0$, then $F$ has a fixed point. -/
theorem exists_fixedPt_of_isCompactValued_of_isDistShrinkStep {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] [IsBeadSpace X] {F : X → Set X}
    (hF : IsCompactValued F) (hbdd : Bornology.IsBounded (⋃ z, F z))
    {α : ℝ} (hα : α < 1) (hstep : IsDistShrinkStep α F)
    (hcenter : ∀ (u : ℕ → X), IsRegularSeq u →
      Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) →
      ∀ x ∈ seqCenter u, IsSubsetCthickeningAt F u x) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x :=
  exists_fixedPt_of_isDistShrinkStep_of_isSubsetCthickeningAt hF.nonempty hbdd hα hstep
    fun u hu hlim x hx ↦ ⟨hF.isCompact x, hcenter u hu hlim x hx⟩

/-- On a complete metric bead space, every bounded, compact-valued Hausdorff-nonexpansive mapping
$F : X \to 2^X$ admitting a sequence $(x_n)$ with $\lim_{n \to \infty} d(x_n, F(x_n)) = 0$ has a
fixed point $x \in F(x)$. -/
theorem exists_fixedPt_of_isHausdorffNonexpansiveMap_of_tendsto_infDist_zero {X : Type*}
    [MetricSpace X] [CompleteSpace X] [IsBeadSpace X] {F : X → Set X}
    (hF : IsCompactValued F) (hbdd : Bornology.IsBounded (⋃ z, F z))
    (hnonexp : IsHausdorffNonexpansiveMap F)
    (happrox : ∃ u : ℕ → X, Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0)) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x :=
  Metric.exists_fixedPt_of_nonexpansive_of_tendsto_infDist_zero hF hbdd
    (fun x y ↦ hnonexp.hausdorffDist_le x y) happrox

/-- On a nonempty complete metric bead space, every bounded, compact-valued
Hausdorff-nonexpansive mapping satisfying `IsDistShrinkStep α F` for some $\alpha < 1$ has a
fixed point. -/
theorem exists_fixedPt_of_isHausdorffNonexpansiveMap_of_isDistShrinkStep {X : Type*}
    [MetricSpace X] [CompleteSpace X] [Nonempty X] [IsBeadSpace X] {F : X → Set X}
    (hF : IsCompactValued F) (hbdd : Bornology.IsBounded (⋃ z, F z))
    (hnonexp : IsHausdorffNonexpansiveMap F) {α : ℝ} (hα : α < 1)
    (hstep : IsDistShrinkStep α F) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x :=
  exists_fixedPt_of_isHausdorffNonexpansiveMap_of_tendsto_infDist_zero hF hbdd hnonexp
    (exists_tendsto_infDist_zero_of_isDistShrinkStep hα hstep)

end BeadFixedPointTheorems

/-! ### Remark 2.8 and Problem 2.9 (``, ``) -/

section RemarkAndProblem

/-- If for each $x \in X$ there exists $y \in F(x)$ realizing $d(y, x) = d(x, F(x))$, then $F$
admits a nearest-point selection $g : X \to X$. -/
theorem exists_nearest_selection {X : Type*} [PseudoMetricSpace X] {F : X → Set X}
    (hnearest : ∀ x : X, ∃ y ∈ F x, dist y x = infDist x (F x)) :
    ∃ g : X → X, ∀ x : X, g x ∈ F x ∧ dist (g x) x = infDist x (F x) := by
  classical
  exact ⟨fun x ↦ (hnearest x).choose, fun x ↦ (hnearest x).choose_spec⟩

/-- Every correspondence with compact nonempty values admits a nearest-point selection. -/
theorem exists_nearest_selection_of_isCompactValued {X : Type*} [PseudoMetricSpace X]
    {F : X → Set X} (hF : IsCompactValued F) :
    ∃ g : X → X, ∀ x : X, g x ∈ F x ∧ dist (g x) x = infDist x (F x) := by
  refine exists_nearest_selection fun x ↦ ?_
  obtain ⟨y, hyF, hdist⟩ := (hF.isCompact x).exists_infDist_eq_dist (hF.nonempty x) x
  exact ⟨y, hyF, by rw [dist_comm, hdist]⟩

/-- Open problem asking whether every bounded, compact-valued Hausdorff-nonexpansive
correspondence $F : X \to 2^X$ on a nonempty complete metric bead space admits an approximate
fixed-point sequence $(u_n)_{n \in \mathbb{N}}$ with $\lim_{n \to \infty} d(u_n, F(u_n)) = 0$. -/
def BeadNonexpansiveApproxFixedPtProperty.{u} : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [Nonempty X] [IsBeadSpace X]
    (F : X → Set X), IsCompactValued F → Bornology.IsBounded (⋃ z, F z) →
      IsHausdorffNonexpansiveMap F →
      ∃ u : ℕ → X, Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0)

/-- If `BeadNonexpansiveApproxFixedPtProperty` holds, then every bounded, compact-valued
Hausdorff-nonexpansive correspondence on a nonempty complete metric bead space admits a fixed
point without requiring `IsDistShrinkStep α F`. -/
theorem exists_fixedPt_of_beadNonexpansiveApproxFixedPtProperty.{u}
    (hprob : BeadNonexpansiveApproxFixedPtProperty.{u}) {X : Type u} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] [IsBeadSpace X] {F : X → Set X}
    (hF : IsCompactValued F) (hbdd : Bornology.IsBounded (⋃ z, F z))
    (hnonexp : IsHausdorffNonexpansiveMap F) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x :=
  exists_fixedPt_of_isHausdorffNonexpansiveMap_of_tendsto_infDist_zero hF hbdd hnonexp
    (hprob X F hF hbdd hnonexp)

end RemarkAndProblem

/-! ### Non-Degenerate Concrete Witness on $[-1, 1]$ -/

section ConcreteWitness

/-- A non-degenerate multivalued correspondence $F(x) = [0, |x|/2]$ on $[-1, 1]$ jointly
satisfying the hypotheses of Theorems 2.5, 2.6, and 2.7. -/
noncomputable def halfAbsIntervalMap (x : Set.Icc (-1 : ℝ) 1) : Set (Set.Icc (-1 : ℝ) 1) :=
  Set.Icc ⟨0, by norm_num, by norm_num⟩
    ⟨|(x : ℝ)| / 2,
      ⟨by linarith [abs_nonneg (x : ℝ)], by have := abs_le.mpr x.2; linarith⟩⟩

/-- Definitional unfolding of `halfAbsIntervalMap`. -/
lemma halfAbsIntervalMap_def (x : Set.Icc (-1 : ℝ) 1) :
    halfAbsIntervalMap x =
      Set.Icc ⟨0, by norm_num, by norm_num⟩
        ⟨|(x : ℝ)| / 2,
          ⟨by linarith [abs_nonneg (x : ℝ)], by have := abs_le.mpr x.2; linarith⟩⟩ :=
  rfl

/-- Membership characterization for `halfAbsIntervalMap`. -/
@[simp, grind =]
lemma mem_halfAbsIntervalMap_iff {x y : Set.Icc (-1 : ℝ) 1} :
    y ∈ halfAbsIntervalMap x ↔ 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ |(x : ℝ)| / 2 :=
  Iff.rfl

/-- The interval $[-1, 1]$ equipped with the Euclidean metric is a bead space. -/
theorem isBeadSpace_Icc_neg_one_one : IsBeadSpace (Set.Icc (-1 : ℝ) 1) := by
  refine ⟨fun r _ β hβ ↦ ⟨β / 4, by positivity, fun x y hxy ↦ ?_⟩⟩
  let z : Set.Icc (-1 : ℝ) 1 :=
    ⟨((x : ℝ) + (y : ℝ)) / 2, by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩
  refine ⟨z, fun w ⟨hwx, hwy⟩ ↦ ?_⟩
  rw [mem_ball, Subtype.dist_eq, Real.dist_eq] at hwx hwy ⊢
  rw [Subtype.dist_eq, Real.dist_eq] at hxy
  rcases abs_lt.mp hwx with ⟨hwx1, hwx2⟩
  rcases abs_lt.mp hwy with ⟨hwy1, hwy2⟩
  rw [abs_lt]
  rcases le_total (x : ℝ) (y : ℝ) with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hxy
    dsimp [z]
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
    dsimp [z]
    constructor <;> linarith

/-- Every value of `halfAbsIntervalMap` is nonempty. -/
theorem halfAbsIntervalMap_nonempty (x : Set.Icc (-1 : ℝ) 1) : (halfAbsIntervalMap x).Nonempty :=
  ⟨⟨0, by norm_num, by norm_num⟩, mem_halfAbsIntervalMap_iff.mpr ⟨le_rfl, by positivity⟩⟩

/-- Every value of `halfAbsIntervalMap` is nonempty and compact. -/
theorem isCompactValued_halfAbsIntervalMap : IsCompactValued halfAbsIntervalMap := by
  have : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompactValued_iff.mpr fun x ↦ ⟨halfAbsIntervalMap_nonempty x, isClosed_Icc.isCompact⟩

/-- The union of all values of `halfAbsIntervalMap` is bounded. -/
theorem isBounded_iUnion_halfAbsIntervalMap :
    Bornology.IsBounded (⋃ z : Set.Icc (-1 : ℝ) 1, halfAbsIntervalMap z) := by
  let zeroPt : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  refine (isBounded_ball (x := zeroPt) (r := 2)).subset fun y _ ↦ ?_
  rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
  have habs : |(y : ℝ)| ≤ 1 := abs_le.mpr y.2
  dsimp [zeroPt]
  rw [sub_zero]
  linarith

/-- `halfAbsIntervalMap` is genuinely multivalued: at $x = 1$, $F(1) = [0, 1/2]$ contains two
distinct points $0 \neq 1/2$. -/
theorem halfAbsIntervalMap_nontrivial_at_one :
    ∃ a b : Set.Icc (-1 : ℝ) 1,
      a ∈ halfAbsIntervalMap ⟨1, by norm_num, by norm_num⟩ ∧
      b ∈ halfAbsIntervalMap ⟨1, by norm_num, by norm_num⟩ ∧ a ≠ b := by
  refine ⟨⟨0, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [mem_halfAbsIntervalMap_iff]
    norm_num
  · rw [mem_halfAbsIntervalMap_iff]
    norm_num
  · intro h
    have hval := congrArg Subtype.val h
    norm_num at hval

/-- `halfAbsIntervalMap` is Hausdorff-nonexpansive on $[-1, 1]$. -/
theorem isHausdorffNonexpansiveMap_halfAbsIntervalMap :
    IsHausdorffNonexpansiveMap halfAbsIntervalMap := by
  refine ⟨halfAbsIntervalMap_nonempty, fun x y ↦
    ⟨isCompactValued_halfAbsIntervalMap.isClosedBoundedValued.hausdorffEDist_ne_top y x, ?_⟩⟩
  have hdir : ∀ (p q : Set.Icc (-1 : ℝ) 1) (a : Set.Icc (-1 : ℝ) 1),
      a ∈ halfAbsIntervalMap p → infDist a (halfAbsIntervalMap q) ≤ 1 * dist p q := by
    intro p q a ha
    rw [one_mul]
    rw [mem_halfAbsIntervalMap_iff] at ha
    by_cases haq : (a : ℝ) ≤ |(q : ℝ)| / 2
    · have ha_mem : a ∈ halfAbsIntervalMap q := mem_halfAbsIntervalMap_iff.mpr ⟨ha.1, haq⟩
      rw [infDist_zero_of_mem ha_mem]
      exact dist_nonneg
    · push Not at haq
      let b : Set.Icc (-1 : ℝ) 1 :=
        ⟨|(q : ℝ)| / 2,
          ⟨by linarith [abs_nonneg (q : ℝ)], by have := abs_le.mpr q.2; linarith⟩⟩
      have hb_mem : b ∈ halfAbsIntervalMap q :=
        mem_halfAbsIntervalMap_iff.mpr ⟨by positivity, le_rfl⟩
      have habs_diff : |(p : ℝ)| - |(q : ℝ)| ≤ |(p : ℝ) - (q : ℝ)| := abs_sub_abs_le_abs_sub _ _
      calc
        infDist a (halfAbsIntervalMap q) ≤ dist a b := infDist_le_dist_of_mem hb_mem
        _ = (a : ℝ) - |(q : ℝ)| / 2 := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by dsimp [b]; linarith)]
        _ ≤ |(p : ℝ)| / 2 - |(q : ℝ)| / 2 := by linarith [ha.2]
        _ ≤ |(p : ℝ) - (q : ℝ)| := by linarith [abs_nonneg ((p : ℝ) - (q : ℝ))]
        _ = dist p q := by rw [Subtype.dist_eq, Real.dist_eq]
  refine hausdorffDist_le_of_infDist (mul_nonneg zero_le_one dist_nonneg)
    (fun a ha ↦ hdir y x a ha) (fun b hb ↦ ?_)
  rw [one_mul, dist_comm]
  simpa using hdir x y b hb

/-- `halfAbsIntervalMap` satisfies `IsDistShrinkStep (1 / 2)` with $\alpha = 1/2 < 1$. -/
theorem isDistShrinkStep_halfAbsIntervalMap : IsDistShrinkStep (1 / 2) halfAbsIntervalMap := by
  intro x
  let y : Set.Icc (-1 : ℝ) 1 :=
    ⟨|(x : ℝ)| / 2,
      ⟨by linarith [abs_nonneg (x : ℝ)], by have := abs_le.mpr x.2; linarith⟩⟩
  have hy_mem : y ∈ halfAbsIntervalMap x :=
    mem_halfAbsIntervalMap_iff.mpr ⟨by positivity, le_rfl⟩
  have hinf_x : |(x : ℝ)| / 2 ≤ infDist x (halfAbsIntervalMap x) := by
    refine (le_infDist (halfAbsIntervalMap_nonempty x)).mpr fun z hz ↦ ?_
    rw [mem_halfAbsIntervalMap_iff] at hz
    rw [Subtype.dist_eq, Real.dist_eq]
    rcases le_total 0 (x : ℝ) with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hz ⊢
      rw [abs_of_nonneg (by linarith [hz.2])]
      linarith [hz.2]
    · rw [abs_of_nonpos hx0] at hz ⊢
      rw [abs_of_nonpos (by linarith [hz.1])]
      linarith [hz.1]
  let z : Set.Icc (-1 : ℝ) 1 :=
    ⟨|(y : ℝ)| / 2,
      ⟨by linarith [abs_nonneg (y : ℝ)], by have := abs_le.mpr y.2; linarith⟩⟩
  have hz_mem : z ∈ halfAbsIntervalMap y :=
    mem_halfAbsIntervalMap_iff.mpr ⟨by positivity, le_rfl⟩
  have hy_nonneg : 0 ≤ (y : ℝ) := by dsimp [y]; positivity
  refine ⟨y, hy_mem, ?_⟩
  calc
    infDist y (halfAbsIntervalMap y) ≤ dist y z := infDist_le_dist_of_mem hz_mem
    _ = (1 / 2 : ℝ) * (|(x : ℝ)| / 2) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp [z]
      rw [abs_of_nonneg hy_nonneg]
      dsimp [y]
      rw [abs_of_nonneg (by linarith [abs_nonneg (x : ℝ)])]
      ring
    _ ≤ (1 / 2 : ℝ) * infDist x (halfAbsIntervalMap x) :=
      mul_le_mul_of_nonneg_left hinf_x (by norm_num)

/-- Fixed-point existence for `halfAbsIntervalMap` via `IsSubsetCthickeningAt`. -/
theorem exists_fixedPt_halfAbsIntervalMap_via_th25 :
    ∃ x : Set.Icc (-1 : ℝ) 1, Function.IsMultivaluedFixedPt halfAbsIntervalMap x := by
  have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have : IsBeadSpace (Set.Icc (-1 : ℝ) 1) := isBeadSpace_Icc_neg_one_one
  exact exists_fixedPt_of_isDistShrinkStep_of_isSubsetCthickeningAt
    halfAbsIntervalMap_nonempty isBounded_iUnion_halfAbsIntervalMap (by norm_num)
    isDistShrinkStep_halfAbsIntervalMap fun u _ _ x _ ↦
      ⟨isCompactValued_halfAbsIntervalMap.isCompact x,
        IsHausdorffNonexpansiveMap.isSubsetCthickeningAt
          isHausdorffNonexpansiveMap_halfAbsIntervalMap u x⟩

/-- Fixed-point existence for `halfAbsIntervalMap` via compact-valued `IsDistShrinkStep`. -/
theorem exists_fixedPt_halfAbsIntervalMap_via_th26 :
    ∃ x : Set.Icc (-1 : ℝ) 1, Function.IsMultivaluedFixedPt halfAbsIntervalMap x := by
  have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have : IsBeadSpace (Set.Icc (-1 : ℝ) 1) := isBeadSpace_Icc_neg_one_one
  exact exists_fixedPt_of_isCompactValued_of_isDistShrinkStep
    isCompactValued_halfAbsIntervalMap isBounded_iUnion_halfAbsIntervalMap (by norm_num)
    isDistShrinkStep_halfAbsIntervalMap fun u _ _ x _ ↦
      IsHausdorffNonexpansiveMap.isSubsetCthickeningAt
        isHausdorffNonexpansiveMap_halfAbsIntervalMap u x

/-- Fixed-point existence for `halfAbsIntervalMap` via Hausdorff-nonexpansive `IsDistShrinkStep`. -/
theorem exists_fixedPt_halfAbsIntervalMap_via_th27 :
    ∃ x : Set.Icc (-1 : ℝ) 1, Function.IsMultivaluedFixedPt halfAbsIntervalMap x := by
  have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have : IsBeadSpace (Set.Icc (-1 : ℝ) 1) := isBeadSpace_Icc_neg_one_one
  exact exists_fixedPt_of_isHausdorffNonexpansiveMap_of_isDistShrinkStep
    isCompactValued_halfAbsIntervalMap isBounded_iUnion_halfAbsIntervalMap
    isHausdorffNonexpansiveMap_halfAbsIntervalMap (by norm_num)
    isDistShrinkStep_halfAbsIntervalMap

end ConcreteWitness

end Papers.arxiv_2104_12393

end
