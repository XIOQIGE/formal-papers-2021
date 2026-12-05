module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yibo Ji, Alexey A. Tuzhilin,
   "Gromov-Hausdorff Distance Between Segment and Circle", arXiv:2101.05762 (v1),
   https://arxiv.org/abs/2101.05762. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05762.NonlinearityDegree

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Topology.Connected.Clopen

/-!
# Circle-Type Gromov–Hausdorff Lower Bound via Nonlinearity Degree

This module formalizes Section 4, Part 2 (`` and its supporting lemmas)
of Yibo Ji and Alexey A. Tuzhilin, *"Gromov–Hausdorff Distance Between Segment and Circle"*
(`arXiv:2101.05762v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. **Correspondence slices and max–min gap**: compact fibers
   $R(x) = \{y \in Y \mid (x, y) \in R\}$ and $f(x) = \max v(R(x)) - \min v(R(\alpha(x)))$.
2. **Upper semicontinuity (``)**:
   $\limsup_{i \to \infty} f(u_i) \le f(x_0)$ whenever $u_i \to x_0$.
3. **Clopen partition under an antipodal involution (``,
   ``)**: when $c(Y) < \mathrm{diam}(X)$ and $\mathrm{dis}(R) < m$, the sets
   $A = \{x \mid f(x) > d\}$ and $B = \{x \mid f(x) < -d\}$ satisfy $\alpha(B) \subseteq A$ and
   $\alpha(A) \subseteq B$, forming a nontrivial clopen partition of $X$.
4. **Main lower bound (``)**:
   $\frac{2}{3}(\mathrm{diam}(X) - c(Y)) \le 2\,\mathrm{d}_{\mathrm{GH}}(X, Y)$.

## Main declarations

- `Papers.arxiv_2101_05762.closedSlice`, `Papers.arxiv_2101_05762.maxMinGap`,
  `Papers.arxiv_2101_05762.limsup_maxMinGap_le`,
  `Papers.arxiv_2101_05762.upperGapSet`, `Papers.arxiv_2101_05762.lowerGapSet`,
  `Papers.arxiv_2101_05762.alpha_image_lowerGapSet_subset_upperGapSet`,
  `Papers.arxiv_2101_05762.alpha_image_upperGapSet_subset_lowerGapSet`,
  `Papers.arxiv_2101_05762.isClopen_upperGapSet`,
  `Papers.arxiv_2101_05762.isClopen_lowerGapSet`,
  `Papers.arxiv_2101_05762.two_thirds_sub_nonlinearityDegree_le_two_mul_ghDist`,
  `Papers.arxiv_2101_05762.sub_nonlinearityDegree_div_three_le_ghDist`,
  `Papers.arxiv_2101_05762.sub_nonlinearityDegree_div_three_le_toReal_correspondenceEGHDist`,
  `Papers.arxiv_2101_05762.ofReal_sub_nonlinearityDegree_div_three_le_correspondenceEGHDist`.

## Source correspondence

In `JiTuzhilin.tex` (`arXiv:2101.05762v1`, inside
`Papers.arxiv_2101_05762`):
- Section 4, lines 509–512: `closedSlice`, `maxMinGap`, `exists_mem_closedSlice_eq_sSup`,
  `exists_mem_closedSlice_eq_sInf`.
- `` (lines 514–547): `limsup_maxMinGap_le`.
- Section 4, lines 549–565: `gap_lt_abs_sub_of_mem_closedSlice`, `maxMinGap_gt_or_lt_neg`,
  `upperGapSet`, `lowerGapSet`, `isClosed_upperGapSet`, `isOpen_lowerGapSet`.
- `` (lines 567–577): `mem_upperGapSet_of_mem_lowerGapSet`,
  `alpha_image_lowerGapSet_subset_upperGapSet`.
- `` (lines 579–596): `mem_lowerGapSet_of_mem_upperGapSet`,
  `alpha_image_upperGapSet_subset_lowerGapSet`.
- `` (lines 496–508, 598–599): `isClopen_upperGapSet`,
  `isClopen_lowerGapSet`, `two_thirds_sub_nonlinearityDegree_le_two_mul_ghDist`,
  `sub_nonlinearityDegree_div_three_le_ghDist`.

## Formalization Notes

Minor proof-prose typographical note (not affecting any theorem statement): in the proof of
`` (lines 574 and 576 of `JiTuzhilin.tex`), the display writes `-f(x)` and
`f(x) \ge d` where the context is `-f(\alpha_x)` and `f(\alpha_x) \ge d`;
`mem_upperGapSet_of_mem_lowerGapSet` proves the intended inequality `-f(\alpha_x) \le f(x) < -d`.
-/

public section

namespace Papers.arxiv_2101_05762

open Filter Set TopologicalSpace
open scoped Topology

/-! ### Section 4.5: Correspondence Slices and the Max–Min Gap Function -/

section SlicesAndGap

/-- The fiber $R(x) = \{y \in Y \mid (x, y) \in R\}$ of a relation $R \subseteq X \times Y$. -/
def closedSlice {X Y : Type*} (R : Set (X × Y)) (x : X) : Set Y := {y | (x, y) ∈ R}

/-- Definitional unfolding of `Papers.arxiv_2101_05762.closedSlice`. -/
theorem closedSlice_def {X Y : Type*} (R : Set (X × Y)) (x : X) :
    closedSlice R x = {y | (x, y) ∈ R} := by rfl

/-- Membership characterization for `Papers.arxiv_2101_05762.closedSlice`. -/
@[simp, grind =]
theorem mem_closedSlice_iff {X Y : Type*} {R : Set (X × Y)} {x : X} {y : Y} :
    y ∈ closedSlice R x ↔ (x, y) ∈ R := by rfl

/-- Every fiber `closedSlice R x` of a correspondence $R$ is nonempty. -/
theorem closedSlice_nonempty {X Y : Type*} {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    (x : X) : (closedSlice R x).Nonempty := hR.exists_right x

/-- Each fiber `closedSlice R x` of a closed relation $R \subseteq X \times Y$ is closed. -/
theorem isClosed_closedSlice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Set (X × Y)} (hRcl : IsClosed R) (x : X) : IsClosed (closedSlice R x) :=
  hRcl.preimage (continuous_const.prodMk continuous_id)

/-- When $Y$ is compact and $R$ is closed, every fiber `closedSlice R x` is compact. -/
theorem isCompact_closedSlice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {R : Set (X × Y)} (hRcl : IsClosed R) (x : X) :
    IsCompact (closedSlice R x) := (isClosed_closedSlice hRcl x).isCompact

/-- Any two points in `closedSlice R x` have distance at most `Metric.distortion R`. -/
theorem dist_le_distortion_of_mem_closedSlice {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] [CompactSpace Y] {R : Set (X × Y)} {x : X}
    {y₁ y₂ : Y} (hy₁ : y₁ ∈ closedSlice R x) (hy₂ : y₂ ∈ closedSlice R x) :
    dist y₁ y₂ ≤ Metric.distortion R := by
  have h := Metric.abs_dist_sub_le_distortion
    (Metric.edistortion_ne_top_of_compactSpace R) hy₁ hy₂
  simpa only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using h

/-- The diameter of any fiber `closedSlice R x` is at most `Metric.distortion R`. -/
theorem diam_closedSlice_le_distortion {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [CompactSpace Y] {R : Set (X × Y)} (x : X) :
    Metric.diam (closedSlice R x) ≤ Metric.distortion R :=
  Metric.diam_le_of_forall_dist_le (Metric.distortion_nonneg R) fun _ hy₁ _ hy₂ ↦
    dist_le_distortion_of_mem_closedSlice hy₁ hy₂

/-- The max–min gap function
$f(x) = \sup v(R(x)) - \inf v(R(\alpha(x)))$ associated to $\alpha : X \to X$,
$R \subseteq X \times Y$, and $v : Y \to \mathbb{R}$. -/
noncomputable def maxMinGap {X Y : Type*} (α : X → X) (R : Set (X × Y)) (v : Y → ℝ)
    (x : X) : ℝ := sSup (v '' closedSlice R x) - sInf (v '' closedSlice R (α x))

/-- Definitional unfolding of `Papers.arxiv_2101_05762.maxMinGap`. -/
theorem maxMinGap_def {X Y : Type*} (α : X → X) (R : Set (X × Y)) (v : Y → ℝ) (x : X) :
    maxMinGap α R v x = sSup (v '' closedSlice R x) - sInf (v '' closedSlice R (α x)) := by rfl

/-- The image $v(R(x))$ is compact whenever $Y$ is compact, $R$ is closed, and $v$ is
continuous. -/
theorem isCompact_image_closedSlice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {R : Set (X × Y)} (hRcl : IsClosed R) {v : Y → ℝ} (hv : Continuous v)
    (x : X) : IsCompact (v '' closedSlice R x) := (isCompact_closedSlice hRcl x).image hv

/-- Every fiber $R(x)$ attains $\sup v(R(x))$. -/
theorem exists_mem_closedSlice_eq_sSup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {R : Set (X × Y)} (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R)
    {v : Y → ℝ} (hv : Continuous v) (x : X) :
    ∃ y ∈ closedSlice R x, v y = sSup (v '' closedSlice R x) :=
  (isCompact_image_closedSlice hRcl hv x).sSup_mem ((closedSlice_nonempty hR x).image v)

/-- Every fiber $R(x)$ attains $\inf v(R(x))$. -/
theorem exists_mem_closedSlice_eq_sInf {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {R : Set (X × Y)} (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R)
    {v : Y → ℝ} (hv : Continuous v) (x : X) :
    ∃ y ∈ closedSlice R x, v y = sInf (v '' closedSlice R x) :=
  (isCompact_image_closedSlice hRcl hv x).sInf_mem ((closedSlice_nonempty hR x).image v)

/-- Every value of $v$ on $R(x)$ satisfies $\inf v(R(x)) \le v(y) \le \sup v(R(x))$. -/
theorem sInf_image_closedSlice_le_and_le_sSup {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {R : Set (X × Y)} (hRcl : IsClosed R) {v : Y → ℝ}
    (hv : Continuous v) {x : X} {y : Y} (hy : y ∈ closedSlice R x) :
    sInf (v '' closedSlice R x) ≤ v y ∧ v y ≤ sSup (v '' closedSlice R x) :=
  have hc := isCompact_image_closedSlice hRcl hv x
  ⟨csInf_le hc.bddBelow ⟨y, hy, rfl⟩, le_csSup hc.bddAbove ⟨y, hy, rfl⟩⟩

/-- On each fiber $R(x)$, $\inf v(R(x)) \le \sup v(R(x))$. -/
theorem sInf_image_closedSlice_le_sSup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {R : Set (X × Y)} (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R)
    {v : Y → ℝ} (hv : Continuous v) (x : X) :
    sInf (v '' closedSlice R x) ≤ sSup (v '' closedSlice R x) :=
  let ⟨_, hy⟩ := closedSlice_nonempty hR x
  let ⟨h1, h2⟩ := sInf_image_closedSlice_le_and_le_sSup hRcl hv hy
  h1.trans h2

/-- Both `sSup (v '' closedSlice R x)` and `sInf (v '' closedSlice R x)` lie in
`Set.Icc (sInf (v '' Set.univ)) (sSup (v '' Set.univ))`. -/
theorem sSup_and_sInf_image_closedSlice_mem_Icc {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    (hRcl : IsClosed R) {v : Y → ℝ} (hv : Continuous v) (x : X) :
    sSup (v '' closedSlice R x) ∈ Set.Icc (sInf (v '' Set.univ)) (sSup (v '' Set.univ)) ∧
      sInf (v '' closedSlice R x) ∈ Set.Icc (sInf (v '' Set.univ)) (sSup (v '' Set.univ)) := by
  have himg := isCompact_univ.image hv
  obtain ⟨y₁, _, hy₁⟩ := exists_mem_closedSlice_eq_sSup hR hRcl hv x
  obtain ⟨y₂, _, hy₂⟩ := exists_mem_closedSlice_eq_sInf hR hRcl hv x
  exact ⟨⟨hy₁ ▸ csInf_le himg.bddBelow ⟨y₁, trivial, rfl⟩,
      hy₁ ▸ le_csSup himg.bddAbove ⟨y₁, trivial, rfl⟩⟩,
    ⟨hy₂ ▸ csInf_le himg.bddBelow ⟨y₂, trivial, rfl⟩,
      hy₂ ▸ le_csSup himg.bddAbove ⟨y₂, trivial, rfl⟩⟩⟩

/-- The gap function `maxMinGap α R v` is uniformly bounded by the global oscillation of `v`. -/
theorem maxMinGap_mem_Icc {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (α : X → X) {R : Set (X × Y)} (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R)
    {v : Y → ℝ} (hv : Continuous v) (x : X) :
    maxMinGap α R v x ∈ Set.Icc (sInf (v '' Set.univ) - sSup (v '' Set.univ))
        (sSup (v '' Set.univ) - sInf (v '' Set.univ)) := by
  have hz := (sSup_and_sInf_image_closedSlice_mem_Icc hR hRcl hv x).1
  have hw := (sSup_and_sInf_image_closedSlice_mem_Icc hR hRcl hv (α x)).2
  rw [maxMinGap_def]
  exact ⟨sub_le_sub hz.1 hw.2, sub_le_sub hz.2 hw.1⟩

end SlicesAndGap

/-! ### Section 4.6: Upper Semicontinuity of the Max–Min Gap (`lem:approximation`) -/

section Approximation

/-- Lemma (`lem:approximation`): for a closed correspondence $R \subseteq X \times Y$ between
compact metric spaces, a continuous function $v : Y \to \mathbb{R}$, and a homeomorphism
$\alpha : X \simeq_t X$, the max–min gap function satisfies
$\limsup_{i \to \infty} f(u_i) \le f(x_0)$ whenever $u_i \to x_0$. -/
theorem limsup_maxMinGap_le {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    [CompactSpace Y] (α : X ≃ₜ X) {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    (hRcl : IsClosed R) {v : Y → ℝ} (hv : Continuous v) {u : ℕ → X} {x₀ : X}
    (hu : Filter.Tendsto u Filter.atTop (𝓝 x₀)) :
    Filter.limsup (fun i ↦ maxMinGap α R v (u i)) Filter.atTop ≤ maxMinGap α R v x₀ := by
  let Rv : Set (X × ℝ) := Prod.map id v '' R
  have hRv_closed : IsClosed Rv := (hRcl.isCompact.image (continuous_id.prodMap hv)).isClosed
  let z : ℕ → ℝ := fun i ↦ sSup (v '' closedSlice R (u i))
  let w : ℕ → ℝ := fun i ↦ sInf (v '' closedSlice R (α (u i)))
  let lo : ℝ := sInf (v '' Set.univ)
  let hi : ℝ := sSup (v '' Set.univ)
  have hz_icc : ∀ᶠ i in Filter.atTop, z i ∈ Set.Icc lo hi :=
    Filter.Eventually.of_forall fun i ↦
      (sSup_and_sInf_image_closedSlice_mem_Icc hR hRcl hv (u i)).1
  have hw_icc : ∀ᶠ i in Filter.atTop, w i ∈ Set.Icc lo hi :=
    Filter.Eventually.of_forall fun i ↦
      (sSup_and_sInf_image_closedSlice_mem_Icc hR hRcl hv (α (u i))).2
  have hneg_w_icc : ∀ᶠ i in Filter.atTop, -w i ∈ Set.Icc (-hi) (-lo) :=
    hw_icc.mono fun _ hw ↦ ⟨neg_le_neg hw.2, neg_le_neg hw.1⟩
  obtain ⟨k, hk_lim, hk_top⟩ := exists_seq_tendsto_limsup
    (Filter.isCoboundedUnder_le_of_eventually_mem_Icc hz_icc)
    (Filter.isBoundedUnder_le_of_eventually_mem_Icc hz_icc)
  obtain ⟨l, hl_lim, hl_top⟩ := exists_seq_tendsto_liminf
    (Filter.isCoboundedUnder_ge_of_eventually_mem_Icc hw_icc)
    (Filter.isBoundedUnder_ge_of_eventually_mem_Icc hw_icc)
  have hmem_z : ∀ i : ℕ, (u (k i), z (k i)) ∈ Rv := fun i ↦ by
    obtain ⟨y, hy_mem, hy_eq⟩ := exists_mem_closedSlice_eq_sSup hR hRcl hv (u (k i))
    exact ⟨(u (k i), y), hy_mem, by simp [z, hy_eq]⟩
  have hmem_w : ∀ i : ℕ, (α (u (l i)), w (l i)) ∈ Rv := fun i ↦ by
    obtain ⟨y, hy_mem, hy_eq⟩ := exists_mem_closedSlice_eq_sInf hR hRcl hv (α (u (l i)))
    exact ⟨(α (u (l i)), y), hy_mem, by simp [w, hy_eq]⟩
  have hz_lim_mem : (x₀, Filter.limsup z Filter.atTop) ∈ Rv :=
    hRv_closed.mem_of_tendsto ((hu.comp hk_top).prodMk_nhds hk_lim)
      (Filter.Eventually.of_forall hmem_z)
  have hw_lim_mem : (α x₀, Filter.liminf w Filter.atTop) ∈ Rv :=
    hRv_closed.mem_of_tendsto
      (((α.continuous.tendsto x₀).comp (hu.comp hl_top)).prodMk_nhds hl_lim)
      (Filter.Eventually.of_forall hmem_w)
  have hz_le : Filter.limsup z Filter.atTop ≤ sSup (v '' closedSlice R x₀) := by
    obtain ⟨⟨x', y⟩, hxyR, hxy_eq⟩ := hz_lim_mem
    obtain ⟨rfl, hy_eq⟩ := Prod.mk.inj hxy_eq
    exact hy_eq ▸ (sInf_image_closedSlice_le_and_le_sSup hRcl hv hxyR).2
  have hw_le : sInf (v '' closedSlice R (α x₀)) ≤ Filter.liminf w Filter.atTop := by
    obtain ⟨⟨x', y⟩, hxyR, hxy_eq⟩ := hw_lim_mem
    obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj hxy_eq
    dsimp only [id_eq] at hx_eq
    exact hy_eq ▸ (sInf_image_closedSlice_le_and_le_sSup hRcl hv (hx_eq ▸ hxyR)).1
  calc
    Filter.limsup (fun i ↦ maxMinGap α R v (u i)) Filter.atTop
        = Filter.limsup (fun i ↦ z i + -w i) Filter.atTop := by
          simp only [maxMinGap_def, z, w, sub_eq_add_neg]
    _ ≤ Filter.limsup z Filter.atTop + Filter.limsup (fun i ↦ -w i) Filter.atTop :=
          Filter.limsup_add_le_of_eventually_mem_Icc hz_icc hneg_w_icc
    _ = Filter.limsup z Filter.atTop - Filter.liminf w Filter.atTop := by
          rw [Filter.limsup_neg_eq_neg_liminf_of_eventually_mem_Icc hw_icc, sub_eq_add_neg]
    _ ≤ sSup (v '' closedSlice R x₀) - sInf (v '' closedSlice R (α x₀)) :=
          sub_le_sub hz_le hw_le
    _ = maxMinGap α R v x₀ := (maxMinGap_def α R v x₀).symm

end Approximation

/-! ### Section 4.7: Clopen Partition & Involution (`lem:alphaAssB`, `lem:alphaBssA`) -/

section PartitionAndInvolution

/-- The upper-gap set $A = \{x \in X \mid d < f(x)\}$ for `maxMinGap α R v`. -/
def upperGapSet {X Y : Type*} (α : X → X) (R : Set (X × Y)) (v : Y → ℝ) (d : ℝ) : Set X :=
  {x : X | d < maxMinGap α R v x}

/-- Definitional unfolding of `Papers.arxiv_2101_05762.upperGapSet`. -/
theorem upperGapSet_def {X Y : Type*} (α : X → X) (R : Set (X × Y)) (v : Y → ℝ) (d : ℝ) :
    upperGapSet α R v d = {x : X | d < maxMinGap α R v x} := by rfl

/-- Membership characterization for `Papers.arxiv_2101_05762.upperGapSet`. -/
@[simp, grind =]
theorem mem_upperGapSet_iff {X Y : Type*} {α : X → X} {R : Set (X × Y)} {v : Y → ℝ} {d : ℝ}
    {x : X} : x ∈ upperGapSet α R v d ↔ d < maxMinGap α R v x := by rfl

/-- The lower-gap set $B = \{x \in X \mid f(x) < -d\}$ for `maxMinGap α R v`. -/
def lowerGapSet {X Y : Type*} (α : X → X) (R : Set (X × Y)) (v : Y → ℝ) (d : ℝ) : Set X :=
  {x : X | maxMinGap α R v x < -d}

/-- Definitional unfolding of `Papers.arxiv_2101_05762.lowerGapSet`. -/
theorem lowerGapSet_def {X Y : Type*} (α : X → X) (R : Set (X × Y)) (v : Y → ℝ) (d : ℝ) :
    lowerGapSet α R v d = {x : X | maxMinGap α R v x < -d} := by rfl

/-- Membership characterization for `Papers.arxiv_2101_05762.lowerGapSet`. -/
@[simp, grind =]
theorem mem_lowerGapSet_iff {X Y : Type*} {α : X → X} {R : Set (X × Y)} {v : Y → ℝ} {d : ℝ}
    {x : X} : x ∈ lowerGapSet α R v d ↔ maxMinGap α R v x < -d := by rfl

/-- Slice separation estimate: if $\mathrm{dist}(\alpha(x), x) = \mathrm{diam}(X)$,
$\mathrm{dis}(R) < \frac{2}{3}(\mathrm{diam}(X) - c(Y))$, and $v$ attains $c(Y)$, then
$|v(y_1) - v(y_2)| > \frac{1}{3}(\mathrm{diam}(X) - c(Y))$ for $y_1 \in R(x)$,
$y_2 \in R(\alpha(x))$. -/
theorem gap_lt_abs_sub_of_mem_closedSlice {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (α : X → X)
    (hα_diam : ∀ x : X, dist (α x) x = Metric.diam (Set.univ : Set X)) {R : Set (X × Y)}
    {v : Y → ℝ} (hv_c : ∀ y₁ y₂ : Y, dist y₁ y₂ - |v y₁ - v y₂| ≤ nonlinearityDegree Y)
    (hdis : Metric.distortion R <
      2 / 3 * (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y))
    (x : X) {y₁ y₂ : Y} (hy₁ : y₁ ∈ closedSlice R x) (hy₂ : y₂ ∈ closedSlice R (α x)) :
    (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3 < |v y₁ - v y₂| := by
  have h_abs := Metric.abs_dist_sub_le_distortion
    (Metric.edistortion_ne_top_of_compactSpace R) hy₁ hy₂
  rw [dist_comm x (α x), hα_diam x] at h_abs
  have h_sub : Metric.diam (Set.univ : Set X) - dist y₁ y₂ ≤ Metric.distortion R :=
    (le_abs_self _).trans h_abs
  have hv_bnd := hv_c y₁ y₂
  linarith

/-- Dichotomy for `maxMinGap α R v`: every $x \in X$ satisfies either $f(x) > d$ or $f(x) < -d$,
where $d = \frac{1}{3}(\mathrm{diam}(X) - c(Y))$. -/
theorem maxMinGap_gt_or_lt_neg {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (α : X → X)
    (hα_diam : ∀ x : X, dist (α x) x = Metric.diam (Set.univ : Set X)) {R : Set (X × Y)}
    (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R) {v : Y → ℝ} (hv : Continuous v)
    (hv_c : ∀ y₁ y₂ : Y, dist y₁ y₂ - |v y₁ - v y₂| ≤ nonlinearityDegree Y)
    (hdis : Metric.distortion R <
      2 / 3 * (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y)) (x : X) :
    (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3 < maxMinGap α R v x ∨
      maxMinGap α R v x < -((Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3) := by
  obtain ⟨y₁, hy₁, hy₁_eq⟩ := exists_mem_closedSlice_eq_sSup hR hRcl hv x
  obtain ⟨y₂, hy₂, hy₂_eq⟩ := exists_mem_closedSlice_eq_sInf hR hRcl hv (α x)
  have hgap := gap_lt_abs_sub_of_mem_closedSlice α hα_diam hv_c hdis x hy₁ hy₂
  rw [maxMinGap_def, ← hy₁_eq, ← hy₂_eq]
  rcases lt_abs.mp hgap with hpos | hneg
  · exact Or.inl hpos
  · exact Or.inr (by linarith)

/-- When $d \ge 0$, `upperGapSet α R v d` and `lowerGapSet α R v d` are disjoint. -/
theorem disjoint_upperGapSet_lowerGapSet {X Y : Type*} (α : X → X) (R : Set (X × Y))
    (v : Y → ℝ) {d : ℝ} (hd : 0 ≤ d) : Disjoint (upperGapSet α R v d) (lowerGapSet α R v d) :=
  Set.disjoint_left.mpr fun _ hxA hxB ↦ by
    rw [mem_upperGapSet_iff] at hxA; rw [mem_lowerGapSet_iff] at hxB; linarith

/-- Under the gap dichotomy, `upperGapSet α R v d` and `lowerGapSet α R v d` cover `X`. -/
theorem upperGapSet_union_lowerGapSet {X Y : Type*} (α : X → X) (R : Set (X × Y)) (v : Y → ℝ)
    {d : ℝ} (hdich : ∀ x : X, d < maxMinGap α R v x ∨ maxMinGap α R v x < -d) :
    upperGapSet α R v d ∪ lowerGapSet α R v d = Set.univ := by
  ext x
  simpa only [Set.mem_union, mem_upperGapSet_iff, mem_lowerGapSet_iff, Set.mem_univ,
    iff_true] using hdich x

/-- Under $d \ge 0$ and the gap dichotomy, `lowerGapSet α R v d = (upperGapSet α R v d)ᶜ`. -/
theorem lowerGapSet_eq_compl_upperGapSet {X Y : Type*} (α : X → X) (R : Set (X × Y)) (v : Y → ℝ)
    {d : ℝ} (hd : 0 ≤ d) (hdich : ∀ x : X, d < maxMinGap α R v x ∨ maxMinGap α R v x < -d) :
    lowerGapSet α R v d = (upperGapSet α R v d)ᶜ := by
  ext x
  simp only [mem_lowerGapSet_iff, Set.mem_compl_iff, mem_upperGapSet_iff, not_lt]
  refine ⟨fun hx ↦ by linarith, fun hx ↦ ?_⟩
  rcases hdich x with hgt | hlt
  · exfalso; linarith
  · exact hlt

/-- Under $d \ge 0$ and the gap dichotomy,
`upperGapSet α R v d = {x : X | d ≤ maxMinGap α R v x}`. -/
theorem upperGapSet_eq_nonStrict {X Y : Type*} (α : X → X) (R : Set (X × Y)) (v : Y → ℝ)
    {d : ℝ} (hd : 0 ≤ d) (hdich : ∀ x : X, d < maxMinGap α R v x ∨ maxMinGap α R v x < -d) :
    upperGapSet α R v d = {x : X | d ≤ maxMinGap α R v x} := by
  ext x
  simp only [mem_upperGapSet_iff, Set.mem_ofPred_eq]
  refine ⟨le_of_lt, fun hx ↦ ?_⟩
  rcases hdich x with hgt | hlt
  · exact hgt
  · exfalso; linarith

/-- The upper-gap set `upperGapSet α R v d` is closed by `lem:approximation`. -/
theorem isClosed_upperGapSet {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    [CompactSpace Y] (α : X ≃ₜ X)
    (hα_diam : ∀ x : X, dist (α x) x = Metric.diam (Set.univ : Set X)) {R : Set (X × Y)}
    (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R) {v : Y → ℝ} (hv : Continuous v)
    (hv_c : ∀ y₁ y₂ : Y, dist y₁ y₂ - |v y₁ - v y₂| ≤ nonlinearityDegree Y)
    (hdis : Metric.distortion R <
      2 / 3 * (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y))
    (hc : nonlinearityDegree Y < Metric.diam (Set.univ : Set X)) :
    IsClosed (upperGapSet α R v
      ((Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3)) := by
  set d : ℝ := (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3
  have hd : 0 ≤ d := by dsimp only [d]; linarith
  have hdich := maxMinGap_gt_or_lt_neg α hα_diam hR hRcl hv hv_c hdis
  have hseq : IsSeqClosed (upperGapSet α R v d) := fun u x₀ hu_mem hu_tend ↦ by
    have hu_icc : ∀ᶠ i in Filter.atTop, maxMinGap α R v (u i) ∈
        Set.Icc (sInf (v '' Set.univ) - sSup (v '' Set.univ))
          (sSup (v '' Set.univ) - sInf (v '' Set.univ)) :=
      Filter.Eventually.of_forall fun i ↦ maxMinGap_mem_Icc α hR hRcl hv (u i)
    have hd_lim := Filter.le_limsup_of_frequently_le
      (Filter.Eventually.of_forall fun i ↦ (mem_upperGapSet_iff.mp (hu_mem i)).le).frequently
      (Filter.isBoundedUnder_le_of_eventually_mem_Icc hu_icc)
    rw [upperGapSet_eq_nonStrict α R v hd hdich]
    exact hd_lim.trans (limsup_maxMinGap_le α hR hRcl hv hu_tend)
  exact hseq.isClosed

/-- The lower-gap set `lowerGapSet α R v d` is open as the complement of `upperGapSet α R v d`. -/
theorem isOpen_lowerGapSet {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    [CompactSpace Y] (α : X ≃ₜ X)
    (hα_diam : ∀ x : X, dist (α x) x = Metric.diam (Set.univ : Set X)) {R : Set (X × Y)}
    (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R) {v : Y → ℝ} (hv : Continuous v)
    (hv_c : ∀ y₁ y₂ : Y, dist y₁ y₂ - |v y₁ - v y₂| ≤ nonlinearityDegree Y)
    (hdis : Metric.distortion R <
      2 / 3 * (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y))
    (hc : nonlinearityDegree Y < Metric.diam (Set.univ : Set X)) :
    IsOpen (lowerGapSet α R v ((Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3)) := by
  set d : ℝ := (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3
  have hd : 0 ≤ d := by dsimp only [d]; linarith
  rw [lowerGapSet_eq_compl_upperGapSet α R v hd
    (maxMinGap_gt_or_lt_neg α hα_diam hR hRcl hv hv_c hdis)]
  exact (isClosed_upperGapSet α hα_diam hR hRcl hv hv_c hdis hc).isOpen_compl

/-- Pointwise form of Lemma (`lem:alphaAssB`): if $\alpha$ is an involution and $x \in B$, then
$-f(\alpha(x)) \le f(x) < -d$, hence $\alpha(x) \in A$. -/
theorem mem_upperGapSet_of_mem_lowerGapSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (α : X → X) (hα_inv : Function.Involutive α) {R : Set (X × Y)}
    (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R) {v : Y → ℝ} (hv : Continuous v)
    {d : ℝ} {x : X} (hx : x ∈ lowerGapSet α R v d) : α x ∈ upperGapSet α R v d := by
  rw [mem_lowerGapSet_iff, maxMinGap_def] at hx
  rw [mem_upperGapSet_iff, maxMinGap_def, hα_inv x]
  have h1 := sInf_image_closedSlice_le_sSup hR hRcl hv x
  have h2 := sInf_image_closedSlice_le_sSup hR hRcl hv (α x)
  linarith

/-- Set form of Lemma (`lem:alphaAssB`): $\alpha(B) \subseteq A$. -/
theorem alpha_image_lowerGapSet_subset_upperGapSet {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (α : X → X) (hα_inv : Function.Involutive α)
    {R : Set (X × Y)} (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R) {v : Y → ℝ}
    (hv : Continuous v) (d : ℝ) : α '' lowerGapSet α R v d ⊆ upperGapSet α R v d := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_upperGapSet_of_mem_lowerGapSet α hα_inv hR hRcl hv hx

/-- Pointwise form of Lemma (`lem:alphaBssA`): if $x \in A$, then $\alpha(x) \in B$. -/
theorem mem_lowerGapSet_of_mem_upperGapSet {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (α : X → X) (hα_inv : Function.Involutive α)
    (hα_diam : ∀ x : X, dist (α x) x = Metric.diam (Set.univ : Set X)) {R : Set (X × Y)}
    (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R) {v : Y → ℝ} (hv_lip : LipschitzWith 1 v)
    (hv_c : ∀ y₁ y₂ : Y, dist y₁ y₂ - |v y₁ - v y₂| ≤ nonlinearityDegree Y)
    (hdis : Metric.distortion R <
      2 / 3 * (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y))
    {x : X} (hx : x ∈ upperGapSet α R v
      ((Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3)) :
    α x ∈ lowerGapSet α R v ((Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3) := by
  set d : ℝ := (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3
  have hm_eq : 2 / 3 * (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) = 2 * d := by
    dsimp only [d]; ring
  have hnot : ∀ z : X, z ∈ upperGapSet α R v d → α z ∈ upperGapSet α R v d →
      sSup (v '' closedSlice R z) ≤ sSup (v '' closedSlice R (α z)) → False := by
    intro z hz _ hmax
    obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := exists_mem_closedSlice_eq_sSup hR hRcl hv_lip.continuous z
    obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := exists_mem_closedSlice_eq_sSup hR hRcl hv_lip.continuous (α z)
    obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := exists_mem_closedSlice_eq_sInf hR hRcl hv_lip.continuous (α z)
    have hsep : d < |v y₀ - v y₁| :=
      gap_lt_abs_sub_of_mem_closedSlice α hα_diam hv_c hdis z hy₀_mem hy₁_mem
    have hvy_le : v y₀ ≤ v y₁ := by simpa only [hy₀_eq, hy₁_eq] using hmax
    have hv_step1 : d + v y₀ < v y₁ := by
      have habs : |v y₀ - v y₁| = v y₁ - v y₀ := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvy_le)]
      linarith
    have hv_step2 : d + v y₂ < v y₀ := by
      rw [mem_upperGapSet_iff, maxMinGap_def, ← hy₀_eq, ← hy₂_eq] at hz
      linarith
    have h_lip : v y₁ - v y₂ ≤ dist y₁ y₂ := (le_abs_self _).trans
      (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hv_lip.dist_le_mul y₁ y₂)
    have h_dist := dist_le_distortion_of_mem_closedSlice hy₁_mem hy₂_mem
    linarith [hm_eq ▸ hdis]
  have hαx_not : α x ∉ upperGapSet α R v d := by
    intro hαx
    rcases le_total (sSup (v '' closedSlice R x)) (sSup (v '' closedSlice R (α x))) with hle | hle
    · exact hnot x hx hαx hle
    · exact hnot (α x) hαx (by rwa [hα_inv x]) (by rwa [hα_inv x])
  rcases maxMinGap_gt_or_lt_neg α hα_diam hR hRcl hv_lip.continuous hv_c hdis (α x) with
    hgt | hlt
  · exact absurd hgt hαx_not
  · exact hlt

/-- Set form of Lemma (`lem:alphaBssA`): $\alpha(A) \subseteq B$. -/
theorem alpha_image_upperGapSet_subset_lowerGapSet {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (α : X → X) (hα_inv : Function.Involutive α)
    (hα_diam : ∀ x : X, dist (α x) x = Metric.diam (Set.univ : Set X)) {R : Set (X × Y)}
    (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R) {v : Y → ℝ} (hv_lip : LipschitzWith 1 v)
    (hv_c : ∀ y₁ y₂ : Y, dist y₁ y₂ - |v y₁ - v y₂| ≤ nonlinearityDegree Y)
    (hdis : Metric.distortion R <
      2 / 3 * (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y)) :
    α '' upperGapSet α R v ((Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3) ⊆
      lowerGapSet α R v ((Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3) := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_lowerGapSet_of_mem_upperGapSet α hα_inv hα_diam hR hRcl hv_lip hv_c hdis hx

/-- The upper-gap set $A$ is clopen under the hypotheses of `` and
$\mathrm{dis}(R) < m$. -/
theorem isClopen_upperGapSet {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    [CompactSpace Y] (α : X ≃ₜ X) (hα_inv : Function.Involutive α)
    (hα_diam : ∀ x : X, dist (α x) x = Metric.diam (Set.univ : Set X)) {R : Set (X × Y)}
    (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R) {v : Y → ℝ} (hv_lip : LipschitzWith 1 v)
    (hv_c : ∀ y₁ y₂ : Y, dist y₁ y₂ - |v y₁ - v y₂| ≤ nonlinearityDegree Y)
    (hdis : Metric.distortion R <
      2 / 3 * (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y))
    (hc : nonlinearityDegree Y < Metric.diam (Set.univ : Set X)) :
    IsClopen (upperGapSet α R v
      ((Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3)) := by
  have hA_closed := isClosed_upperGapSet α hα_diam hR hRcl hv_lip.continuous hv_c hdis hc
  have hB_open := isOpen_lowerGapSet α hα_diam hR hRcl hv_lip.continuous hv_c hdis hc
  have hpre : α ⁻¹' lowerGapSet α R v
      ((Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3) =
      upperGapSet α R v ((Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3) := by
    ext x
    refine ⟨fun hx ↦ ?_,
      fun hx ↦ mem_lowerGapSet_of_mem_upperGapSet α hα_inv hα_diam hR hRcl hv_lip hv_c hdis hx⟩
    have hmem := mem_upperGapSet_of_mem_lowerGapSet α hα_inv hR hRcl hv_lip.continuous hx
    simpa only [hα_inv x] using hmem
  exact ⟨hA_closed, hpre ▸ hB_open.preimage α.continuous⟩

/-- The lower-gap set $B$ is clopen under the hypotheses of `` and
$\mathrm{dis}(R) < m$. -/
theorem isClopen_lowerGapSet {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    [CompactSpace Y] (α : X ≃ₜ X) (hα_inv : Function.Involutive α)
    (hα_diam : ∀ x : X, dist (α x) x = Metric.diam (Set.univ : Set X)) {R : Set (X × Y)}
    (hR : Metric.IsCorrespondence R) (hRcl : IsClosed R) {v : Y → ℝ} (hv_lip : LipschitzWith 1 v)
    (hv_c : ∀ y₁ y₂ : Y, dist y₁ y₂ - |v y₁ - v y₂| ≤ nonlinearityDegree Y)
    (hdis : Metric.distortion R <
      2 / 3 * (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y))
    (hc : nonlinearityDegree Y < Metric.diam (Set.univ : Set X)) :
    IsClopen (lowerGapSet α R v
      ((Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3)) := by
  set d : ℝ := (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3
  have hd : 0 ≤ d := by dsimp only [d]; linarith
  rw [lowerGapSet_eq_compl_upperGapSet α R v hd
    (maxMinGap_gt_or_lt_neg α hα_diam hR hRcl hv_lip.continuous hv_c hdis)]
  exact (isClopen_upperGapSet α hα_inv hα_diam hR hRcl hv_lip hv_c hdis hc).compl

end PartitionAndInvolution

/-! ### Section 4.8: Main Theorem (`thm:circle-cvalued`) -/

section MainTheorem

/-- Theorem (``): if $X$ is a connected compact metric space equipped
with an involutive homeomorphism $\alpha : X \simeq_t X$ satisfying
$\mathrm{dist}(\alpha(x), x) = \mathrm{diam}(X)$ for all $x \in X$, and $Y$ is a nonempty compact
metric space with $c(Y) < \mathrm{diam}(X)$, then
$\frac{2}{3}\bigl(\mathrm{diam}(X) - c(Y)\bigr) \le 2\,\mathrm{d}_{\mathrm{GH}}(X, Y)$. -/
theorem two_thirds_sub_nonlinearityDegree_le_two_mul_ghDist
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (α : X ≃ₜ X) (hα_inv : Function.Involutive α)
    (hα_diam : ∀ x : X, dist (α x) x = Metric.diam (Set.univ : Set X))
    (hc : nonlinearityDegree Y < Metric.diam (Set.univ : Set X)) :
    2 / 3 * (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) ≤
      2 * GromovHausdorff.ghDist X Y := by
  by_contra! h_lt
  set m : ℝ := 2 / 3 * (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y)
  set d : ℝ := (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3
  set S : Set ℝ := Metric.distortion '' {R : Set (X × Y) | Metric.IsCorrespondence R ∧ IsClosed R}
  have hS_ne : S.Nonempty := by
    let x₀ := Classical.arbitrary X
    let y₀ := Classical.arbitrary Y
    refine ⟨Metric.distortion (Set.univ : Set (X × Y)), ⟨Set.univ, ⟨?_, isClosed_univ⟩, rfl⟩⟩
    exact Metric.isCorrespondence_iff.mpr ⟨fun _ ↦ ⟨y₀, trivial⟩, fun _ ↦ ⟨x₀, trivial⟩⟩
  have hsInf_lt : sInf S < m := by
    have hgh_eq := ghDist_eq_half_sInf_isClosed_distortion X Y
    change GromovHausdorff.ghDist X Y = sInf S / 2 at hgh_eq
    dsimp only [m] at h_lt ⊢
    linarith
  obtain ⟨_, ⟨R, ⟨hR, hRcl⟩, rfl⟩, hdis⟩ := exists_lt_of_csInf_lt hS_ne hsInf_lt
  obtain ⟨v, hv_lip, -, hv_sup⟩ := exists_lipschitzWith_eq_nonlinearityDegree Y
  have hv_c : ∀ y₁ y₂ : Y, dist y₁ y₂ - |v y₁ - v y₂| ≤ nonlinearityDegree Y := fun y₁ y₂ ↦ by
    have hSbdd : BddAbove (Set.range fun p : Y × Y ↦ dist p.1 p.2 - |v p.1 - v p.2|) :=
      ⟨Metric.diam (Set.univ : Set Y), by
        rintro _ ⟨p, rfl⟩
        exact (sub_le_self _ (abs_nonneg _)).trans
          (Metric.dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial)⟩
    exact hv_sup ▸ le_csSup hSbdd ⟨(y₁, y₂), rfl⟩
  have hA_clopen := isClopen_upperGapSet α hα_inv hα_diam hR hRcl hv_lip hv_c hdis hc
  have hd : 0 ≤ d := by dsimp only [d]; linarith
  have h_univ := upperGapSet_union_lowerGapSet α R v
    (maxMinGap_gt_or_lt_neg α hα_diam hR hRcl hv_lip.continuous hv_c hdis)
  let x₀ : X := Classical.arbitrary X
  rcases isClopen_iff.mp hA_clopen with hA_empty | hA_univ
  · change upperGapSet α R v d = ∅ at hA_empty
    have hx₀_union : x₀ ∈ upperGapSet α R v d ∪ lowerGapSet α R v d := h_univ ▸ Set.mem_univ x₀
    have hx₀_B : x₀ ∈ lowerGapSet α R v d := by
      simpa only [hA_empty, Set.empty_union] using hx₀_union
    have hmem_A := mem_upperGapSet_of_mem_lowerGapSet α hα_inv hR hRcl hv_lip.continuous hx₀_B
    rw [hA_empty] at hmem_A
    exact hmem_A
  · have hmem_B : α x₀ ∈ lowerGapSet α R v d :=
      mem_lowerGapSet_of_mem_upperGapSet α hα_inv hα_diam hR hRcl hv_lip hv_c hdis
        (hA_univ.symm ▸ Set.mem_univ x₀)
    have hmem_A : α x₀ ∈ upperGapSet α R v d := hA_univ.symm ▸ Set.mem_univ (α x₀)
    exact (Set.disjoint_left.mp (disjoint_upperGapSet_lowerGapSet α R v hd) hmem_A) hmem_B

/-- Divided-by-two form of ``:
$\frac{1}{3}(\mathrm{diam}(X) - c(Y)) \le \mathrm{d}_{\mathrm{GH}}(X, Y)$. -/
theorem sub_nonlinearityDegree_div_three_le_ghDist
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (α : X ≃ₜ X) (hα_inv : Function.Involutive α)
    (hα_diam : ∀ x : X, dist (α x) x = Metric.diam (Set.univ : Set X))
    (hc : nonlinearityDegree Y < Metric.diam (Set.univ : Set X)) :
    (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3 ≤
      GromovHausdorff.ghDist X Y := by
  linarith [two_thirds_sub_nonlinearityDegree_le_two_mul_ghDist α hα_inv hα_diam hc]

/-- Real `Metric.correspondenceEGHDist` version of ``:
$\frac{1}{3}(\mathrm{diam}(X) - c(Y)) \le
(\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y)).\mathrm{toReal}$. -/
theorem sub_nonlinearityDegree_div_three_le_toReal_correspondenceEGHDist
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (α : X ≃ₜ X) (hα_inv : Function.Involutive α)
    (hα_diam : ∀ x : X, dist (α x) x = Metric.diam (Set.univ : Set X))
    (hc : nonlinearityDegree Y < Metric.diam (Set.univ : Set X)) :
    (Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3 ≤
      (Metric.correspondenceEGHDist X Y).toReal := by
  rw [← GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist]
  exact sub_nonlinearityDegree_div_three_le_ghDist α hα_inv hα_diam hc

/-- Extended `ℝ≥0∞` `Metric.correspondenceEGHDist` version of ``:
$\mathrm{ENNReal.ofReal}\!\left(\frac{1}{3}(\mathrm{diam}(X) - c(Y))\right) \le
\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y)$. -/
theorem ofReal_sub_nonlinearityDegree_div_three_le_correspondenceEGHDist
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (α : X ≃ₜ X) (hα_inv : Function.Involutive α)
    (hα_diam : ∀ x : X, dist (α x) x = Metric.diam (Set.univ : Set X))
    (hc : nonlinearityDegree Y < Metric.diam (Set.univ : Set X)) :
    ENNReal.ofReal ((Metric.diam (Set.univ : Set X) - nonlinearityDegree Y) / 3) ≤
      Metric.correspondenceEGHDist X Y := by
  rw [GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist]
  exact ENNReal.ofReal_le_ofReal (sub_nonlinearityDegree_div_three_le_ghDist α hα_inv hα_diam hc)

end MainTheorem

end Papers.arxiv_2101_05762
