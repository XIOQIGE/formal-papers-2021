module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Dong Hong, Chun-Yen Shen, "The Group
   Action Method and Radial Projection", arXiv:2111.12327, https://arxiv.org/abs/2111.12327.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12327.Basic
public import PaperLib.MeasureTheory.Geometric.PointwiseFrostman

/-!
# Positive-Distance Splitting of Frostman Measures and Radial Projection Positivity

Formalization of Section 4 of Guo-Dong Hong and Chun-Yen Shen,
*The Group Action Method and Radial Projection* (`arXiv:2111.12327`):

1. **Lemma 4.1 (`exists_compact_subsets_pos_dist_of_isFrostmanMeasure`)**: Any compact set
   $E \subseteq \mathbb{R}^d$ supporting a nontrivial $(s, C, r_0)$-Frostman measure $\mu$ with
   $s > 0$ decomposes into two positively separated compact subsets $E_1, E_2 \subseteq E$ with
   $\mu(E_1) > 0$ and $\mu(E_2) > 0$.
2. **Dimension and non-hyperplane corollaries**: Both subsets inherit $\dim_{\mathcal{H}} E_i \ge s$
   via the mass distribution principle (`MeasureTheory.IsFrostmanMeasure.ofReal_le_dimH`), and
   when $s > d - 1$ neither subset lies in a proper linear subspace of $\mathbb{R}^d$.
3. **Measure positivity from $L^p$ radial projection density**: Whenever $E_1, E_2 \subseteq E$
   are disjoint and some $x \in E_2$ pushes $\mu|_{E_1}$ forward under $\pi_x$ to a measure
   absolutely continuous with respect to $(d-1)$-dimensional Hausdorff measure on
   $\mathbb{S}^{d-1}$, $\mathcal{S}(E)$ has strictly positive $(d-1)$-dimensional Hausdorff
   measure (and in dimension $d = 2$, $\mathcal{A}(E)$ has positive $1$-dimensional Hausdorff
   measure).

## Main declarations

- `Papers.arxiv_2111_12327.measure_singleton_eq_zero_of_isFrostmanMeasure`: singletons have zero
  mass under any Frostman measure of positive exponent `s > 0`.
- `Papers.arxiv_2111_12327.exists_compact_subsets_pos_dist_of_isFrostmanMeasure`: Lemma 4.1 of
  `arXiv:2111.12327`, yielding positively separated compact subsets `E₁, E₂ ⊆ E` of positive
  `μ`-measure.
- `Papers.arxiv_2111_12327.exists_compact_subsets_pos_dist_and_dimH_ge`: strengthened form of
  Lemma 4.1 recording `ENNReal.ofReal s ≤ dimH E₁` and `ENNReal.ofReal s ≤ dimH E₂`.
- `Papers.arxiv_2111_12327.hausdorffMeasure_unitVectorSet_pos_of_absolutelyContinuous_radialProj`:
  positivity of `μHE[d - 1] ((↑) '' unitVectorSet E)` from an absolutely continuous radial
  projection pushforward at a basepoint `x ∈ E₂`.
- `Papers.arxiv_2111_12327.hausdorffMeasure_angleSet_pos_of_pos_radialProj`: in dimension `2`,
  positivity of `μHE[1] (EuclideanSpace.radialProj x '' E₁)` for `x ∈ E₂` implies
  `0 < μHE[1] (angleSet E)`.

## Source correspondence

- `main.tex` (Section 4.1, lines 850–860, Lemma 4.1):
  `measure_singleton_eq_zero_of_isFrostmanMeasure`,
  `exists_compact_subsets_pos_dist_of_isFrostmanMeasure`,
  `exists_compact_subsets_pos_dist_and_dimH_ge`.
- `main.tex` (Section 4.2, lines 862–864, and Section 1, line 212):
  `not_subset_subspace_of_ofReal_lt_dimH`,
  `hausdorffMeasure_unitVectorSet_pos_of_absolutelyContinuous_radialProj`,
  `hausdorffMeasure_angleSet_pos_of_pos_radialProj`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2111_12327

section FrostmanSplitting

variable {d : ℕ}

/-- Any `(s, C, r₀)`-Frostman measure with strictly positive exponent `s > 0` assigns measure zero
to every singleton `{x}`. -/
theorem measure_singleton_eq_zero_of_isFrostmanMeasure
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {s : ℝ} {C r₀ : ℝ≥0∞}
    (hs : 0 < s) (hμ : IsFrostmanMeasure μ s C r₀) (x : EuclideanSpace ℝ (Fin d)) :
    μ {x} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  rcases eq_or_ne C 0 with rfl | hC0
  · set r : ℝ≥0∞ := min r₀ 1
    have hr_pos : 0 < r := lt_min hμ.r₀_pos zero_lt_one
    have hsub : ({x} : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedEBall x r :=
      singleton_subset_iff.mpr mem_closedEBall_self
    calc
      μ {x} ≤ μ (closedEBall x r) := measure_mono hsub
      _ ≤ 0 * r ^ s := hμ.measure_closedEBall_le x (min_le_left _ _)
      _ = 0 := zero_mul _
      _ ≤ (ε : ℝ≥0∞) := zero_le
  · set c : ℝ := C.toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hC0 hμ.const_ne_top
    set rCut : ℝ := if r₀ = ⊤ then 1 else min 1 (r₀.toReal / 2)
    have hrCut_pos : 0 < rCut := by
      dsimp [rCut]
      split_ifs with hr₀
      · exact zero_lt_one
      · exact lt_min zero_lt_one (half_pos (ENNReal.toReal_pos hμ.r₀_pos.ne' hr₀))
    have hrCut_le : ENNReal.ofReal rCut ≤ r₀ := by
      dsimp [rCut]
      split_ifs with hr₀
      · simp [hr₀]
      · refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
        calc
          ENNReal.ofReal (r₀.toReal / 2) ≤ ENNReal.ofReal r₀.toReal :=
            ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
          _ = r₀ := ENNReal.ofReal_toReal hr₀
    set r : ℝ := min rCut ((NNReal.toReal ε / (2 * c)) ^ s⁻¹)
    have hr_pos : 0 < r :=
      lt_min hrCut_pos (Real.rpow_pos_of_pos (div_pos (NNReal.coe_pos.mpr hε) (by positivity)) _)
    have hr_le_r₀ : ENNReal.ofReal r ≤ r₀ :=
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hrCut_le
    have hsub : ({x} : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedEBall x (ENNReal.ofReal r) :=
      singleton_subset_iff.mpr mem_closedEBall_self
    have hr_pow : r ^ s ≤ NNReal.toReal ε / (2 * c) := by
      calc
        r ^ s ≤ ((NNReal.toReal ε / (2 * c)) ^ s⁻¹) ^ s :=
          Real.rpow_le_rpow hr_pos.le (min_le_right _ _) hs.le
        _ = NNReal.toReal ε / (2 * c) :=
          Real.rpow_inv_rpow (div_nonneg (NNReal.coe_pos.mpr hε).le (by positivity)) hs.ne'
    calc
      μ {x} ≤ μ (closedEBall x (ENNReal.ofReal r)) := measure_mono hsub
      _ ≤ C * (ENNReal.ofReal r) ^ s := hμ.measure_closedEBall_le x hr_le_r₀
      _ = ENNReal.ofReal c * ENNReal.ofReal (r ^ s) := by
          rw [ENNReal.ofReal_toReal hμ.const_ne_top, ENNReal.ofReal_rpow_of_pos hr_pos]
      _ = ENNReal.ofReal (c * r ^ s) :=
          (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
      _ ≤ ENNReal.ofReal (NNReal.toReal ε / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc
            c * r ^ s ≤ c * (NNReal.toReal ε / (2 * c)) :=
              mul_le_mul_of_nonneg_left hr_pow hc_pos.le
            _ = NNReal.toReal ε / 2 := by field_simp
      _ ≤ (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (half_le_self (NNReal.coe_pos.mpr hε).le)

private lemma exists_mem_compact_forall_ball_pos
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hμK : 0 < μ K) :
    ∃ x₀ ∈ K, ∀ r : ℝ, 0 < r → 0 < μ (K ∩ ball x₀ r) := by
  by_contra! h
  choose r hr_pos hr_zero using h
  have hcov : K ⊆ ⋃ x : K, ball (x : EuclideanSpace ℝ (Fin d)) (r x.1 x.2) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos x hx)⟩
  obtain ⟨S, hScov⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (r x.1 x.2))
    (fun _ ↦ isOpen_ball) hcov
  have hKsub : K ⊆ ⋃ x ∈ S, (K ∩ ball x.1 (r x.1 x.2)) := by
    intro y hy
    obtain ⟨x, hxS, hyx⟩ := mem_iUnion₂.mp (hScov hy)
    exact mem_iUnion₂.mpr ⟨x, hxS, hy, hyx⟩
  have hzero : μ K = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      μ K ≤ μ (⋃ x ∈ S, (K ∩ ball x.1 (r x.1 x.2))) := measure_mono hKsub
      _ ≤ ∑ x ∈ S, μ (K ∩ ball x.1 (r x.1 x.2)) := measure_biUnion_finset_le S _
      _ = 0 := Finset.sum_eq_zero fun x _ ↦ le_antisymm (hr_zero x.1 x.2) zero_le
  exact hμK.ne' hzero

/-- **Lemma 4.1 (`arXiv:2111.12327`)**: If `E ⊆ ℝ^d` is compact and `μ` is an `(s, C, r₀)`-Frostman
measure with `s > 0` and `0 < μ E`, then there exist positively separated compact subsets
`E₁, E₂ ⊆ E` (`δ ≤ dist x y` for all `x ∈ E₁, y ∈ E₂`, with `δ > 0`) such that `0 < μ E₁` and
`0 < μ E₂`. -/
theorem exists_compact_subsets_pos_dist_of_isFrostmanMeasure
    {E : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {s : ℝ} {C r₀ : ℝ≥0∞}
    (hE : IsCompact E) (hs : 0 < s) (hμ : IsFrostmanMeasure μ s C r₀)
    (hμE_pos : 0 < μ E) :
    ∃ (E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ),
      IsCompact E₁ ∧ E₁ ⊆ E ∧ IsCompact E₂ ∧ E₂ ⊆ E ∧
      0 < μ E₁ ∧ 0 < μ E₂ ∧ 0 < δ ∧ ∀ x ∈ E₁, ∀ y ∈ E₂, δ ≤ dist x y := by
  obtain ⟨x₁, hx₁E, hx₁_ball⟩ := exists_mem_compact_forall_ball_pos hE hμE_pos
  have hsingle : μ {x₁} = 0 := measure_singleton_eq_zero_of_isFrostmanMeasure hs hμ x₁
  have hdiff_pos : 0 < μ (E \ {x₁}) := by
    rwa [measure_sdiff_null hsingle]
  have hunion : E \ {x₁} = ⋃ n : ℕ, (E \ ball x₁ (1 / ((n : ℝ) + 1))) := by
    ext y
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_iUnion, mem_ball, not_lt]
    constructor
    · rintro ⟨hyE, hyx₁⟩
      have hd : 0 < dist y x₁ := dist_pos.mpr hyx₁
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      refine ⟨n, hyE, ?_⟩
      simpa [one_div] using hn.le
    · rintro ⟨n, hyE, hnd⟩
      refine ⟨hyE, fun hyx₁ ↦ ?_⟩
      subst hyx₁
      rw [dist_self] at hnd
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hmono : Monotone fun n : ℕ ↦ E \ ball x₁ (1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    refine sdiff_subset_sdiff_right (ball_subset_ball ?_)
    gcongr
  rw [hunion, hmono.measure_iUnion] at hdiff_pos
  obtain ⟨n, hn_pos⟩ := lt_iSup_iff.mp hdiff_pos
  set K₂ : Set (EuclideanSpace ℝ (Fin d)) := E \ ball x₁ (1 / ((n : ℝ) + 1))
  have hK₂_compact : IsCompact K₂ := hE.diff isOpen_ball
  obtain ⟨x₂, hx₂K₂, hx₂_ball⟩ := exists_mem_compact_forall_ball_pos hK₂_compact hn_pos
  have hx₂E : x₂ ∈ E := hx₂K₂.1
  have hx₁₂ : x₁ ≠ x₂ := by
    intro h_eq
    subst h_eq
    have hnot : x₁ ∉ ball x₁ (1 / ((n : ℝ) + 1)) := hx₂K₂.2
    exact hnot (mem_ball_self (by positivity))
  set δ : ℝ := dist x₁ x₂ / 3
  have hδ : 0 < δ := div_pos (dist_pos.mpr hx₁₂) zero_lt_three
  refine ⟨E ∩ closedBall x₁ δ, E ∩ closedBall x₂ δ, δ,
    hE.inter_right isClosed_closedBall, inter_subset_left,
    hE.inter_right isClosed_closedBall, inter_subset_left,
    ?_, ?_, hδ, ?_⟩
  · exact (hx₁_ball δ hδ).trans_le
      (measure_mono (inter_subset_inter_right E ball_subset_closedBall))
  · have hsub : K₂ ∩ ball x₂ δ ⊆ E ∩ closedBall x₂ δ :=
      inter_subset_inter sdiff_subset ball_subset_closedBall
    exact (hx₂_ball δ hδ).trans_le (measure_mono hsub)
  · intro y₁ hy₁ y₂ hy₂
    have hd1 : dist x₁ y₁ ≤ δ := by
      rw [dist_comm]
      exact mem_closedBall.mp hy₁.2
    have hd2 : dist y₂ x₂ ≤ δ := mem_closedBall.mp hy₂.2
    have htri : dist x₁ x₂ ≤ dist x₁ y₁ + dist y₁ y₂ + dist y₂ x₂ :=
      dist_triangle4 x₁ y₁ y₂ x₂
    linarith [show dist x₁ x₂ = 3 * δ by dsimp [δ]; ring]

/-- Strengthened Lemma 4.1 recording the Hausdorff dimension lower bounds
`ENNReal.ofReal s ≤ dimH Eᵢ` on both positively separated subsets via the mass distribution
principle. -/
theorem exists_compact_subsets_pos_dist_and_dimH_ge
    {E : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {s : ℝ} {C r₀ : ℝ≥0∞}
    (hE : IsCompact E) (hs : 0 < s) (hμ : IsFrostmanMeasure μ s C r₀)
    (hμE_pos : 0 < μ E) :
    ∃ (E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ),
      IsCompact E₁ ∧ E₁ ⊆ E ∧ IsCompact E₂ ∧ E₂ ⊆ E ∧
      0 < μ E₁ ∧ 0 < μ E₂ ∧ 0 < δ ∧
      (∀ x ∈ E₁, ∀ y ∈ E₂, δ ≤ dist x y) ∧
      ENNReal.ofReal s ≤ dimH E₁ ∧ ENNReal.ofReal s ≤ dimH E₂ := by
  obtain ⟨E₁, E₂, δ, hE₁c, hE₁E, hE₂c, hE₂E, hμ₁, hμ₂, hδ, hsep⟩ :=
    exists_compact_subsets_pos_dist_of_isFrostmanMeasure hE hs hμ hμE_pos
  refine ⟨E₁, E₂, δ, hE₁c, hE₁E, hE₂c, hE₂E, hμ₁, hμ₂, hδ, hsep, ?_, ?_⟩
  · have hμ₁_frost : IsFrostmanMeasure (μ.restrict E₁) s C r₀ := hμ.restrict E₁
    have hμ₁_self : (μ.restrict E₁) E₁ ≠ 0 := by
      rw [Measure.restrict_apply_self]
      exact hμ₁.ne'
    exact hμ₁_frost.ofReal_le_dimH hμ₁_self
  · have hμ₂_frost : IsFrostmanMeasure (μ.restrict E₂) s C r₀ := hμ.restrict E₂
    have hμ₂_self : (μ.restrict E₂) E₂ ≠ 0 := by
      rw [Measure.restrict_apply_self]
      exact hμ₂.ne'
    exact hμ₂_frost.ofReal_le_dimH hμ₂_self

/-- Any set `E₁ ⊆ ℝ^d` with `ENNReal.ofReal (d - 1 : ℝ) < dimH E₁` cannot be contained in a
proper linear subspace of `ℝ^d`. -/
theorem not_subset_subspace_of_ofReal_lt_dimH
    {E₁ : Set (EuclideanSpace ℝ (Fin d))} {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hW : Module.finrank ℝ W < d)
    (hdim : ENNReal.ofReal ((d : ℝ) - 1) < dimH E₁) :
    ¬ E₁ ⊆ (W : Set (EuclideanSpace ℝ (Fin d))) := by
  intro hsub
  have hd : 1 ≤ d := Nat.one_le_of_lt hW
  have hcast : ENNReal.ofReal ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hd, ENNReal.ofReal_natCast]
  have hW_eq : (W : Set (EuclideanSpace ℝ (Fin d))) = Subtype.val '' (univ : Set W) := by
    ext z; simp
  have hle : dimH E₁ ≤ ((d - 1 : ℕ) : ℝ≥0∞) := by
    calc
      dimH E₁ ≤ dimH (W : Set (EuclideanSpace ℝ (Fin d))) := dimH_mono hsub
      _ = dimH (univ : Set W) := by rw [hW_eq, isometry_subtype_coe.dimH_image]
      _ = (Module.finrank ℝ W : ℝ≥0∞) := Real.dimH_univ_eq_finrank W
      _ ≤ ((d - 1 : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (Nat.le_sub_one_of_lt hW)
  rw [hcast] at hdim
  exact not_lt_of_ge hle hdim

/-- **Section 4.2 Measure Positivity Step (`arXiv:2111.12327`)**: If `E₁, E₂ ⊆ E` are disjoint
subsets of `ℝ^d`, `μ₁` is a finite measure with `0 < μ₁ E₁`, and for some basepoint `x ∈ E₂` the
radial projection pushforward `μ₁.map (EuclideanSpace.radialProj x)` is absolutely continuous with
respect to `(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map (↑)`, then the spanned
unit vector set `unitVectorSet E` has strictly positive `(d - 1)`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_unitVectorSet_pos_of_absolutelyContinuous_radialProj
    {E E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    {μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hE₁E : E₁ ⊆ E) (hE₂E : E₂ ⊆ E)
    (hdisj : ∀ y ∈ E₁, ∀ z ∈ E₂, y ≠ z)
    (hμ₁E₁ : 0 < μ₁ E₁)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E₂)
    (hac : μ₁.map (EuclideanSpace.radialProj x) ≪
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map (↑))) :
    0 < μHE[d - 1] ((↑) '' unitVectorSet E : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hsub :
      EuclideanSpace.radialProj x '' E₁ ⊆
        ((↑) '' unitVectorSet E : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨y, hy, rfl⟩
    have hxy : x ≠ y := (hdisj y hy x hx).symm
    exact ⟨⟨EuclideanSpace.radialProj x y,
        EuclideanSpace.radialProj_mem_sphere_of_ne hxy.symm⟩,
      radialProj_mem_unitVectorSet (hE₂E hx) (hE₁E hy) hxy, rfl⟩
  have hmeas : Measurable (EuclideanSpace.radialProj x) := by
    rw [show EuclideanSpace.radialProj x = fun y ↦ ‖y - x‖⁻¹ • (y - x) from
      funext (EuclideanSpace.radialProj_def x)]
    fun_prop
  have hS_null :
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.map (↑))
        (((↑) '' unitVectorSet E : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
    rw [← TauCeti.euclideanHausdorffMeasure_restrict_sphere, Measure.restrict_apply']
    · simp only [finrank_euclideanSpace_fin]
      exact measure_mono_null inter_subset_left hzero
    · exact isClosed_sphere.measurableSet
  have hmap_null :
      μ₁.map (EuclideanSpace.radialProj x) (((↑) '' unitVectorSet E : Set _)) = 0 :=
    hac hS_null
  have hE₁_sub : E₁ ⊆ EuclideanSpace.radialProj x ⁻¹' (((↑) '' unitVectorSet E : Set _)) :=
    fun y hy ↦ hsub (mem_image_of_mem _ hy)
  exact hμ₁E₁.ne' (measure_mono_null hE₁_sub
    (le_antisymm ((Measure.le_map_apply hmeas.aemeasurable _).trans hmap_null.le) zero_le))

/-- **Section 1 / 4.2 Angle-Set Positivity in `ℝ²` (`arXiv:2111.12327`)**: If `E₁, E₂ ⊆ E` are
disjoint subsets of `ℝ²` and some `x ∈ E₂` satisfies
`0 < μH[1] (EuclideanSpace.radialProj x '' E₁)`, then the triangle angle set `angleSet E` has
strictly positive `1`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_angleSet_pos_of_pos_radialProj
    {E E₁ E₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hE₁E : E₁ ⊆ E) (hE₂E : E₂ ⊆ E)
    (hdisj : ∀ y ∈ E₁, ∀ z ∈ E₂, y ≠ z)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ E₂)
    (hpos : 0 < μH[1] (EuclideanSpace.radialProj x '' E₁)) :
    0 < μH[1] (angleSet E) := by
  have hE₁_ne : E₁.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hpos
  obtain ⟨y₀, hy₀E₁⟩ := hE₁_ne
  have hxy₀ : x ≠ y₀ := (hdisj y₀ hy₀E₁ x hx).symm
  set u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.radialProj x y₀
  have hu₀_norm : ‖u₀‖ = 1 := EuclideanSpace.norm_radialProj_of_ne hxy₀.symm
  have h01 : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) hu₀_norm
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity : 0 ≤ u₀ 0 ^ 2 + u₀ 1 ^ 2)] using hsq
  let u₁ : EuclideanSpace ℝ (Fin 2) := !₂[-(u₀ 1), u₀ 0]
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [u₁, Real.norm_eq_abs, sq_abs, add_comm, h01]
  have hu₀₁_inner : ⟪u₀, u₁⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [u₁, dotProduct, Fin.sum_univ_two, star_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := (fun θ ↦ Real.cos θ • u₀ + Real.sin θ • u₁)
  have hφ_lip : LipschitzWith 1 φ := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    have hdiff : φ a - φ b = (Real.cos a - Real.cos b) • u₀ + (Real.sin a - Real.sin b) • u₁ := by
      simp only [φ, sub_smul]
      abel
    have horth : ⟪(Real.cos a - Real.cos b) • u₀, (Real.sin a - Real.sin b) • u₁⟫ = 0 := by
      rw [inner_smul_left, inner_smul_right, hu₀₁_inner]
      simp
    have hnorm_sq :
        ‖φ a - φ b‖ ^ 2 = (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 := by
      rw [hdiff, norm_add_sq_real, horth, norm_smul, norm_smul, hu₀_norm, hu₁_norm]
      simp [Real.norm_eq_abs, sq_abs]
    have htrig : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 ≤ (a - b) ^ 2 := by
      have h1 : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
          (2 * Real.sin ((a - b) / 2)) ^ 2 := by
        have hcos := Real.cos_sub_cos a b
        have hsin := Real.sin_sub_sin a b
        calc
          (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2
              = (-2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2)) ^ 2 +
                  (2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2)) ^ 2 := by
                rw [hcos, hsin]
          _ = (2 * Real.sin ((a - b) / 2)) ^ 2 *
                (Real.sin ((a + b) / 2) ^ 2 + Real.cos ((a + b) / 2) ^ 2) := by ring
          _ = (2 * Real.sin ((a - b) / 2)) ^ 2 := by
                rw [Real.sin_sq_add_cos_sq, mul_one]
      have hsin_le : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
      have h2 : |2 * Real.sin ((a - b) / 2)| ≤ |a - b| := by
        calc
          |2 * Real.sin ((a - b) / 2)| = 2 * |Real.sin ((a - b) / 2)| := by
            rw [abs_mul, abs_two]
          _ ≤ 2 * |(a - b) / 2| := mul_le_mul_of_nonneg_left hsin_le zero_le_two
          _ = |a - b| := by
            rw [abs_div, abs_two]
            linarith [abs_nonneg (a - b)]
      have hsq_le : (2 * Real.sin ((a - b) / 2)) ^ 2 ≤ (a - b) ^ 2 := by
        rw [← sq_abs (2 * Real.sin ((a - b) / 2)), ← sq_abs (a - b)]
        exact sq_le_sq.mpr (by rwa [abs_abs, abs_abs])
      linarith
    have hnorm_le_abs : ‖φ a - φ b‖ ≤ |a - b| := by
      nlinarith [norm_nonneg (φ a - φ b), abs_nonneg (a - b), sq_abs (a - b)]
    simpa [Real.dist_eq] using hnorm_le_abs
  have hφ_angle : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      InnerProductGeometry.angle u₀ (φ θ) = |θ| := by
    intro θ hθ
    change Real.arccos (⟪u₀, φ θ⟫ / (‖u₀‖ * ‖φ θ‖)) = |θ|
    have hφ_norm : ‖φ θ‖ = 1 := by
      have horth : ⟪Real.cos θ • u₀, Real.sin θ • u₁⟫ = 0 := by
        rw [inner_smul_left, inner_smul_right, hu₀₁_inner]; simp
      have hsq : ‖φ θ‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, horth, norm_smul, norm_smul, hu₀_norm, hu₁_norm]
        simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero, add_zero]
        exact Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg (φ θ)]
    have hinner : ⟪u₀, φ θ⟫ = Real.cos θ := by
      simp only [φ, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hu₀_norm, hu₀₁_inner]
      ring
    rw [hinner, hu₀_norm, hφ_norm, mul_one, div_one, ← Real.cos_abs,
      Real.arccos_cos (abs_nonneg θ) (abs_le.mpr hθ)]
  have hφ_surj : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      ∃ θ ∈ Icc (-Real.pi) Real.pi, φ θ = u := by
    intro u hu
    set c : ℝ := ⟪u₀, u⟫
    set s : ℝ := ⟪u₁, u⟫
    have hc_eq : c = u₀ 0 * u 0 + u₀ 1 * u 1 := by
      rw [show c = ⟪u₀, u⟫ from rfl, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_two, star_trivial]
      ring
    have hs_eq : s = -u₀ 1 * u 0 + u₀ 0 * u 1 := by
      rw [show s = ⟪u₁, u⟫ from rfl, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [u₁, dotProduct, Fin.sum_univ_two, star_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) hu
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by positivity : 0 ≤ u 0 ^ 2 + u 1 ^ 2)] using hsq
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      rw [hc_eq, hs_eq]
      calc
        (u₀ 0 * u 0 + u₀ 1 * u 1) ^ 2 + (-u₀ 1 * u 0 + u₀ 0 * u 1) ^ 2
            = (u₀ 0 ^ 2 + u₀ 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
        _ = 1 := by rw [h01, hu_sq, mul_one]
    let z : ℂ := ⟨c, s⟩
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp [z, hcs]
    have hz_ne : z ≠ 0 := by
      intro hz0
      simp [hz0] at hz_norm
    refine ⟨Complex.arg z, ⟨Complex.neg_pi_lt_arg z |>.le, Complex.arg_le_pi z⟩, ?_⟩
    have hcos : Real.cos (Complex.arg z) = c := by
      have := Complex.cos_arg hz_ne
      simpa [z, hz_norm] using this
    have hsin : Real.sin (Complex.arg z) = s := by
      have := Complex.sin_arg z
      simpa [z, hz_norm] using this
    ext i
    fin_cases i
    · simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcos, hsin, hc_eq, hs_eq, u₁]
      calc
        (u₀ 0 * u 0 + u₀ 1 * u 1) * u₀ 0 + (-u₀ 1 * u 0 + u₀ 0 * u 1) * -u₀ 1
            = (u₀ 0 ^ 2 + u₀ 1 ^ 2) * u 0 := by ring
        _ = u 0 := by rw [h01, one_mul]
    · simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcos, hsin, hc_eq, hs_eq, u₁]
      calc
        (u₀ 0 * u 0 + u₀ 1 * u 1) * u₀ 1 + (-u₀ 1 * u 0 + u₀ 0 * u 1) * u₀ 0
            = (u₀ 0 ^ 2 + u₀ 1 ^ 2) * u 1 := by ring
        _ = u 1 := by rw [h01, one_mul]
  let A_pos : Set ℝ := {θ ∈ Icc (0 : ℝ) Real.pi | θ ∈ angleSet E}
  let A_neg : Set ℝ := {θ ∈ Icc (-Real.pi) 0 | -θ ∈ angleSet E}
  have hcov_S : EuclideanSpace.radialProj x '' (E₁ \ {y₀}) ⊆ φ '' A_pos ∪ φ '' A_neg := by
    rintro _ ⟨y, ⟨hyE₁, hyy₀⟩, rfl⟩
    have hxy : x ≠ y := (hdisj y hyE₁ x hx).symm
    have hy₀y : y₀ ≠ y := Ne.symm hyy₀
    obtain ⟨θ, hθ, hφθ⟩ :=
      hφ_surj (EuclideanSpace.radialProj x y) (EuclideanSpace.norm_radialProj_of_ne hxy.symm)
    have hang_mem : |θ| ∈ angleSet E := by
      rw [← hφ_angle θ hθ, hφθ]
      refine ⟨x, hE₂E hx, y₀, hE₁E hy₀E₁, y, hE₁E hyE₁, hxy₀, hxy, hy₀y, ?_⟩
      change InnerProductGeometry.angle (y₀ -ᵥ x) (y -ᵥ x) =
        InnerProductGeometry.angle u₀ (EuclideanSpace.radialProj x y)
      rw [vsub_eq_sub, vsub_eq_sub, show u₀ = EuclideanSpace.radialProj x y₀ from rfl,
        EuclideanSpace.radialProj_def, EuclideanSpace.radialProj_def,
        InnerProductGeometry.angle_smul_left_of_pos _ _
          (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hxy₀.symm))),
        InnerProductGeometry.angle_smul_right_of_pos _ _
          (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)))]
    rcases le_total 0 θ with hθ0 | hθ0
    · left
      refine ⟨θ, ⟨⟨hθ0, hθ.2⟩, ?_⟩, hφθ⟩
      rwa [abs_of_nonneg hθ0] at hang_mem
    · right
      refine ⟨θ, ⟨⟨hθ.1, hθ0⟩, ?_⟩, hφθ⟩
      rwa [abs_of_nonpos hθ0] at hang_mem
  have hS_pos : 0 < μH[1] (EuclideanSpace.radialProj x '' (E₁ \ {y₀})) := by
    have hsub :
        EuclideanSpace.radialProj x '' E₁ ⊆
          EuclideanSpace.radialProj x '' (E₁ \ {y₀}) ∪ {EuclideanSpace.radialProj x y₀} := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases hy0 : y = y₀
      · subst hy0; exact Or.inr rfl
      · exact Or.inl ⟨y, ⟨hy, hy0⟩, rfl⟩
    have : NullSingletonClass (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) :=
      Measure.nullSingletonClass_hausdorff _ zero_lt_one
    rw [pos_iff_ne_zero] at hpos ⊢
    intro h0
    apply hpos
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff]
    exact ⟨h0, measure_singleton _⟩
  have hpiece_pos : 0 < μH[1] A_pos ∨ 0 < μH[1] A_neg := by
    by_contra! hall
    have h0_pos : μH[1] A_pos = 0 := le_antisymm hall.1 zero_le
    have h0_neg : μH[1] A_neg = 0 := le_antisymm hall.2 zero_le
    have hφ_pos : μH[1] (φ '' A_pos) = 0 := by
      have hle := hφ_lip.hausdorffMeasure_image_le (d := 1) zero_le_one A_pos
      rw [h0_pos] at hle
      simpa using hle
    have hφ_neg : μH[1] (φ '' A_neg) = 0 := by
      have hle := hφ_lip.hausdorffMeasure_image_le (d := 1) zero_le_one A_neg
      rw [h0_neg] at hle
      simpa using hle
    have hS0 : μH[1] (EuclideanSpace.radialProj x '' (E₁ \ {y₀})) = 0 := by
      refine measure_mono_null hcov_S ?_
      rw [measure_union_null_iff]
      exact ⟨hφ_pos, hφ_neg⟩
    exact hS_pos.ne' hS0
  rcases hpiece_pos with hposA | hnegA
  · exact hposA.trans_le (measure_mono fun _ h ↦ h.2)
  · have hsub_neg : A_neg ⊆ Neg.neg '' angleSet E := by
      intro θ hθ
      exact ⟨-θ, hθ.2, neg_neg θ⟩
    calc
      0 < μH[1] A_neg := hnegA
      _ ≤ μH[1] (Neg.neg '' angleSet E) := measure_mono hsub_neg
      _ = μH[1] (angleSet E) :=
        isometry_neg.hausdorffMeasure_image (Or.inl zero_le_one) (angleSet E)

end FrostmanSplitting

end Papers.arxiv_2111_12327
