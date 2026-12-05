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

public import Papers.arxiv_2111_12327.SplittingLemma
import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import PaperLib.MeasureTheory.RadialProjection.VisibilityEnergy

/-!
# Planar Unit-Vector and Triangle Angle-Set Measure Positivity (Proposition 1.3)

Formalization of Proposition 1.3 and its Section 4.2 proof from Guo-Dong Hong and Chun-Yen Shen,
*The Group Action Method and Radial Projection* (`arXiv:2111.12327`, Section 1, lines 212–216,
and Section 4.2, lines 862–864):

1. **Positively separated subsets with positive radial projection image
   (`exists_center_hausdorffMeasure_radialProj_pos_of_isCompact`)**: Any compact subset
   $E \subseteq \mathbb{R}^2$ with $\dim_{\mathcal{H}} E > 1$ decomposes via Frostman's lemma
   (`MeasureTheory.exists_frostmanMeasure_of_isCompact`) and Lemma 4.1
   (`exists_compact_subsets_pos_dist_and_dimH_ge`) into positively separated compact
   subsets $E_1, E_2 \subseteq E$ with $\dim_{\mathcal{H}} E_1 \ge s > 1$ and
   $\dim_{\mathcal{H}} E_2 \ge s$. By the Mattila–Orponen radial visibility theorem
   (`MeasureTheory.dimH_radialProj_hausdorffMeasure_zero_le`), the exceptional set of
   centers $y$ where $\mathcal{H}^1(\pi_y(E_1)) = 0$ has Hausdorff dimension at most
   $2 - \dim_{\mathcal{H}} E_1 \le 2 - s < s \le \dim_{\mathcal{H}} E_2$, yielding a center
   $x \in E_2$ with $\mathcal{H}^1(\pi_x(E_1)) > 0$.
2. **Planar unit-vector set positivity
   (`hausdorffMeasure_unitVectorSet_pos_of_isCompact_of_one_lt_dimH`)**: Since
   $\pi_x(E_1) \subseteq \mathcal{S}(E)$ for $x \in E_2$ disjoint from $E_1$, any compact set
   $E \subseteq \mathbb{R}^2$ with $\dim_{\mathcal{H}} E > 1$ satisfies
   $\mathcal{H}^1(\mathcal{S}(E)) > 0$.
3. **Proposition 1.3 (`proposition_1_3`)**: Combining the positive radial projection image with
   `hausdorffMeasure_angleSet_pos_of_pos_radialProj` yields $\mathcal{H}^1(\mathcal{A}(E)) > 0$
   for every compact set $E \subseteq \mathbb{R}^2$ with $\dim_{\mathcal{H}} E > 1$.

## Main declarations

- `Papers.arxiv_2111_12327.exists_center_hausdorffMeasure_radialProj_pos_of_isCompact`:
  Section 4.2 decomposition producing positively separated compact subsets `E₁, E₂ ⊆ E` and a
  center `x ∈ E₂` with `0 < μH[1] (EuclideanSpace.radialProj x '' E₁)`.
- `Papers.arxiv_2111_12327.hausdorffMeasure_unitVectorSet_pos_of_isCompact_of_one_lt_dimH`:
  positivity of `μH[1] ((↑) '' unitVectorSet E)` for compact `E ⊆ ℝ²` with `(1 : ℝ≥0∞) < dimH E`.
- `Papers.arxiv_2111_12327.proposition_1_3`: **Proposition 1.3** of `arXiv:2111.12327`, proving
  `0 < μH[1] (angleSet E)` for every compact `E ⊆ ℝ²` with `(1 : ℝ≥0∞) < dimH E`.

## Source correspondence

- `main.tex` (Section 4.2, lines 862–864):
  `exists_center_hausdorffMeasure_radialProj_pos_of_isCompact`,
  `hausdorffMeasure_unitVectorSet_pos_of_isCompact_of_one_lt_dimH`.
- `main.tex` (Section 1, lines 212–216, Proposition 1.3):
  `proposition_1_3`.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2111_12327

section PlanarAngleBound

/-- **Section 4.2 Decomposition Step (`arXiv:2111.12327`)**: Any compact set `E ⊆ ℝ²` with
`(1 : ℝ≥0∞) < dimH E` contains positively separated compact subsets `E₁, E₂ ⊆ E` and a
basepoint `x ∈ E₂` such that `0 < μH[1] (EuclideanSpace.radialProj x '' E₁)`. -/
theorem exists_center_hausdorffMeasure_radialProj_pos_of_isCompact
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : IsCompact E)
    (hdim : (1 : ℝ≥0∞) < dimH E) :
    ∃ (E₁ E₂ : Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      IsCompact E₁ ∧ E₁ ⊆ E ∧ IsCompact E₂ ∧ E₂ ⊆ E ∧ x ∈ E₂ ∧ 0 < δ ∧
      (∀ y ∈ E₁, ∀ z ∈ E₂, δ ≤ dist y z) ∧
      0 < μH[1] (EuclideanSpace.radialProj x '' E₁) := by
  obtain ⟨s, hs_nonneg, hs1, hsE⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdim
  have hs_gt_one : 1 < s := by
    by_contra! hle
    have hle1 : ENNReal.ofReal s ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hle
    exact not_lt_of_ge hle1 hs1
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt_one
  have hμHs_top : μH[s] E = ⊤ :=
    hausdorffMeasure_of_lt_dimH (d := NNReal.mk s hs_nonneg)
      (by simpa [ENNReal.ofReal_eq_coe_nnreal hs_nonneg] using hsE)
  have hμHs_pos : 0 < μH[s] E := by
    rw [hμHs_top]
    exact ENNReal.zero_lt_top
  obtain ⟨μ, C, _, _, hμE_pos, hFrost⟩ :=
    MeasureTheory.exists_frostmanMeasure_of_isCompact hs_pos.le hE hμHs_pos
  obtain ⟨E₁, E₂, δ, hE₁c, hE₁E, hE₂c, hE₂E, _, _, hδ, hsep, hs_dim₁, hs_dim₂⟩ :=
    exists_compact_subsets_pos_dist_and_dimH_ge hE hs_pos hFrost hμE_pos
  have hdim₁_gt : ENNReal.ofReal ((2 : ℝ) - 1) < dimH E₁ := by
    have hsub1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hsub1, ENNReal.ofReal_one]
    exact lt_of_lt_of_le hs1 hs_dim₁
  have hexcept := MeasureTheory.dimH_radialProj_hausdorffMeasure_zero_le
    (d := 2) hE₁c.measurableSet hdim₁_gt
  have hs_le_toReal : s ≤ (dimH E₁).toReal := by
    calc
      s = (ENNReal.ofReal s).toReal := (ENNReal.toReal_ofReal hs_pos.le).symm
      _ ≤ (dimH E₁).toReal :=
        ENNReal.toReal_mono (MeasureTheory.dimH_euclidean_lt_top E₁).ne hs_dim₁
  have hexcept_lt_dim₂ :
      dimH {y : EuclideanSpace ℝ (Fin 2) |
        μH[(2 : ℝ) - 1] (EuclideanSpace.radialProjSet y E₁) = 0} < dimH E₂ := by
    calc
      dimH {y : EuclideanSpace ℝ (Fin 2) |
          μH[(2 : ℝ) - 1] (EuclideanSpace.radialProjSet y E₁) = 0}
        ≤ ENNReal.ofReal (2 * ((2 : ℝ) - 1) - (dimH E₁).toReal) := hexcept
      _ < ENNReal.ofReal s :=
        (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by linarith)
      _ ≤ dimH E₂ := hs_dim₂
  have hnot_sub :
      ¬ E₂ ⊆ {y : EuclideanSpace ℝ (Fin 2) |
        μH[(2 : ℝ) - 1] (EuclideanSpace.radialProjSet y E₁) = 0} := fun hsub ↦
    not_lt_of_ge (dimH_mono hsub) hexcept_lt_dim₂
  rw [not_subset] at hnot_sub
  obtain ⟨x, hxE₂, hx_ne⟩ := hnot_sub
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  change μH[(2 : ℝ) - 1] (EuclideanSpace.radialProjSet x E₁) ≠ 0 at hx_ne
  rw [h21] at hx_ne
  have hdiff : E₁ \ {x} = E₁ := by
    ext y
    simp only [Set.mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]
    intro hy hyx
    subst hyx
    linarith [hsep y hy y hxE₂, dist_self y]
  have himg :
      Subtype.val '' EuclideanSpace.radialProjSet x E₁ =
        EuclideanSpace.radialProj x '' E₁ := by
    rw [EuclideanSpace.image_coe_radialProjSet, hdiff]
  have hpos_rad : 0 < μH[1] (EuclideanSpace.radialProj x '' E₁) := by
    rw [← himg, MeasureTheory.hausdorffMeasure_image_coe_radialProjSet zero_le_one x E₁]
    exact pos_iff_ne_zero.mpr hx_ne
  exact ⟨E₁, E₂, δ, x, hE₁c, hE₁E, hE₂c, hE₂E, hxE₂, hδ, hsep, hpos_rad⟩

/-- **Planar Unit-Vector Set Positivity (`arXiv:2111.12327`, Section 4.2)**: Every compact set
`E ⊆ ℝ²` with `(1 : ℝ≥0∞) < dimH E` spans a unit-vector direction set `unitVectorSet E` of
strictly positive `1`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_unitVectorSet_pos_of_isCompact_of_one_lt_dimH
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : IsCompact E)
    (hdim : (1 : ℝ≥0∞) < dimH E) :
    0 < μH[1] ((↑) '' unitVectorSet E : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨E₁, E₂, δ, x, _, hE₁E, _, hE₂E, hx, hδ, hsep, hpos⟩ :=
    exists_center_hausdorffMeasure_radialProj_pos_of_isCompact hE hdim
  have hsub :
      EuclideanSpace.radialProj x '' E₁ ⊆
        ((↑) '' unitVectorSet E : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro _ ⟨y, hy, rfl⟩
    have hxy : x ≠ y := by
      intro hyx
      subst hyx
      linarith [hsep x hy x hx, dist_self x]
    exact ⟨⟨EuclideanSpace.radialProj x y,
        EuclideanSpace.radialProj_mem_sphere_of_ne hxy.symm⟩,
      radialProj_mem_unitVectorSet (hE₂E hx) (hE₁E hy) hxy, rfl⟩
  exact hpos.trans_le (measure_mono hsub)

/-- **Proposition 1.3 (`arXiv:2111.12327`)**: For every compact set `E ⊆ ℝ²` with
`(1 : ℝ≥0∞) < dimH E`, the triangle angle set `angleSet E` has strictly positive
`1`-dimensional Hausdorff measure (`0 < μH[1] (angleSet E)`). -/
theorem proposition_1_3
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : IsCompact E)
    (hdim : (1 : ℝ≥0∞) < dimH E) :
    0 < μH[1] (angleSet E) := by
  obtain ⟨E₁, E₂, δ, x, _, hE₁E, _, hE₂E, hx, hδ, hsep, hpos⟩ :=
    exists_center_hausdorffMeasure_radialProj_pos_of_isCompact hE hdim
  have hdisj : ∀ y ∈ E₁, ∀ z ∈ E₂, y ≠ z := by
    intro y hy z hz hyz
    subst hyz
    linarith [hsep y hy y hz, dist_self y]
  exact hausdorffMeasure_angleSet_pos_of_pos_radialProj hE₁E hE₂E hdisj hx hpos

/-- Intended-domain non-vacuity witness: the closed unit disk in `ℝ²` satisfies every hypothesis
and the positive `1`-dimensional Hausdorff measure conclusion of `proposition_1_3`. -/
theorem proposition_1_3_nonvacuous :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    IsCompact E ∧ (1 : ℝ≥0∞) < dimH E ∧ 0 < μH[1] (angleSet E) := by
  intro E
  have hE : IsCompact E := isCompact_closedBall 0 1
  have hdim : (1 : ℝ≥0∞) < dimH E :=
    lt_of_lt_of_le (show (1 : ℝ≥0∞) < 2 by norm_num)
      (by simpa using le_dimH_closedBall (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one)
  exact ⟨hE, hdim, proposition_1_3 hE hdim⟩

end PlanarAngleBound

end Papers.arxiv_2111_12327
