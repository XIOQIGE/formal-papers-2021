module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Machiel van Frankenhuijsen, Clayton Moore
   Williams, "The Fractal Dimension of Product Sets", arXiv:2102.13050 (v2),
   https://arxiv.org/abs/2102.13050. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13050.BaseDigitSets
public import Papers.arxiv_2102_13050.MinkowskiOuterContent
public import Papers.arxiv_2102_13050.NonstandardMinkowski

/-!
# Generalized Falconer Construction and Failure of Product-Summability

Formalizes Section 4 (lines 401–436) and Section 4.1 ("The Dimensions of `A × B`", lines 437–465,
using the Hausdorff-vs-upper-Minkowski bound from
`Papers.«arxiv-2102.13050».MinkowskiOuterContent`) of Machiel van Frankenhuijsen and Clayton Moore
Williams, *The Fractal Dimension of Product Sets* (`arXiv:2102.13050v2`), proving `dimH (A × B) = 1`
and `HasMinkowskiDim (A × B) 1` for complementary digit-support sets, constructing `falconerSetA d`
and `falconerSetB d` with `dimH = 0` and `upperMinkowskiDim = 1`, refuting `IsProductSummable` for
both Hausdorff dimension and upper Minkowski dimension, proving
`nonstdMinkowskiDim Q ε (falconerSetB d) = 1 - nonstdMinkowskiDim Q ε (falconerSetA d)`, bounding
`nonstdMinkowskiDim Q ε` in `[0, 1]`, and proving that every `α ∈ [0, 1]` can be realized as
`nonstdMinkowskiDim Q ε (falconerSetA d)` for all free `Q` by choosing `(ε n)`.

## Main declarations

* `tendsto_minkowskiLogRatio_baseSet_add_compl`, `hasMinkowskiDim_euclideanProdSet_baseSet`,
  `minkowskiDim_euclideanProdSet_baseSet`, `upperMinkowskiDim_euclideanProdSet_baseSet`,
  `minkowskiCoverDim_euclideanProdSet_baseSet`, `ballCoverNumber_le_euclideanProdSet_left`,
  `diagOrthogonalProj`, `lipschitzWith_one_diagOrthogonalProj`,
  `image_diagOrthogonalProj_euclideanProdSet_baseSet`, `dimH_euclideanProdSet_baseSet`,
  `nonstdMinkowskiDim_euclideanProdSet_baseSet`, `nonstdMinkowskiDim_baseSet_add_compl`,
  `nonstdMinkowskiDim_baseSet_compl`
* `falconerBlockEnds`, `falconerBlockEndA`, `falconerBlockEndB`, `falconerBlockA`,
  `falconerBlockB`, `falconerBlockA_zero`, `falconerBlockB_zero`, `falconerBlockA_one`,
  `falconerBlockB_one`, `ncard_falconerBlockA_succ`, `ncard_falconerBlockB_succ`,
  `falconerIndexSet`, `falconerSetA`, `falconerSetB`, `dimH_falconerSetA`, `dimH_falconerSetB`,
  `upperMinkowskiDim_falconerSetA`, `upperMinkowskiDim_falconerSetB`,
  `dimH_euclideanProdSet_falconerSet`, `hasMinkowskiDim_euclideanProdSet_falconerSet`,
  `not_isProductSummable_dimH`, `not_isProductSummable_toReal_dimH`,
  `not_isProductSummable_upperMinkowskiDim`, `nonstdMinkowskiDim_falconerSetB_eq_one_sub`,
  `nonstdMinkowskiDim_falconerSetA_mem_Icc`, `nonstdMinkowskiDim_falconerSetB_mem_Icc`,
  `exists_seq_nonstdMinkowskiDim_falconerSetA_eq`,
  `nonstdMinkowskiDim_falconerSetA_sequence_dependence`

## Source correspondence

* `main.tex` (`arXiv:2102.13050v2`):
  - Section 4 (`\label{sets not product summable section}`, lines 401–436): `falconerBlockEnds`,
    `falconerBlockEndA`, `falconerBlockEndB`, `falconerBlockA`, `falconerBlockB`,
    `falconerBlockA_zero`, `falconerBlockB_zero`, `falconerBlockA_one`, `falconerBlockB_one`,
    `ncard_falconerBlockA_succ`, `ncard_falconerBlockB_succ`,
    `le_freedomCount_falconerIndexSet_blockEndA`,
    `freedomCount_compl_falconerIndexSet_blockEndA_le`, `falconerIndexSet`, `falconerSetA`,
    `falconerSetB`, `dimH_falconerSetA`, `dimH_falconerSetB`, `upperMinkowskiDim_falconerSetA`,
    `upperMinkowskiDim_falconerSetB`, `nonstdMinkowskiDim_falconerSetA_mem_Icc`,
    `nonstdMinkowskiDim_falconerSetB_mem_Icc`, `exists_seq_nonstdMinkowskiDim_falconerSetA_eq`,
    `nonstdMinkowskiDim_falconerSetA_sequence_dependence`
  - Section 4.1 (`The Dimensions of A × B`, `\label{minkgeqhaus}`, lines 437–465):
    `tendsto_minkowskiLogRatio_baseSet_add_compl`, `diagOrthogonalProj`,
    `lipschitzWith_one_diagOrthogonalProj`, `image_diagOrthogonalProj_euclideanProdSet_baseSet`,
    `dimH_euclideanProdSet_baseSet`, `hasMinkowskiDim_euclideanProdSet_baseSet`,
    `minkowskiDim_euclideanProdSet_baseSet`, `upperMinkowskiDim_euclideanProdSet_baseSet`,
    `hasMinkowskiDim_euclideanProdSet_falconerSet`, `dimH_euclideanProdSet_falconerSet`,
    `not_isProductSummable_dimH`, `not_isProductSummable_toReal_dimH`,
    `not_isProductSummable_upperMinkowskiDim`, `nonstdMinkowskiDim_euclideanProdSet_baseSet`,
    `nonstdMinkowskiDim_baseSet_add_compl`, `nonstdMinkowskiDim_baseSet_compl`,
    `nonstdMinkowskiDim_falconerSetB_eq_one_sub`
  - Supplementary (`arXiv:2102.13050v1` Section 1.1 / general Euclidean covering lemmas):
    `minkowskiCoverDim_euclideanProdSet_baseSet`, `ballCoverNumber_le_euclideanProdSet_left`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Bornology Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Dimensions of the Product `baseSet d S × baseSet d Sᶜ` -/

section ProductSetDimensions

/-- For `2 ≤ d` and any `S : Set ℕ`, the sum of Minkowski logarithmic ratios
`minkowskiLogRatio (baseSet d S) ε + minkowskiLogRatio (baseSet d Sᶜ) ε` tends to `1` as
`ε → 0⁺`. -/
theorem tendsto_minkowskiLogRatio_baseSet_add_compl {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    Filter.Tendsto
      (fun ε ↦ minkowskiLogRatio (baseSet d S) ε + minkowskiLogRatio (baseSet d Sᶜ) ε)
      (𝓝[>] 0) (𝓝 1) := by
  let C : ℝ := 2 * (1 + Real.log 3 / Real.log d)
  have hC_tend : Filter.Tendsto
      (fun ε : ℝ ↦ C / (⌊Real.log (1 / ε) / Real.log d⌋₊ : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_scaleIndex_atTop hd)
  have hsub : Filter.Tendsto
      (fun ε ↦ (minkowskiLogRatio (baseSet d S) ε + minkowskiLogRatio (baseSet d Sᶜ) ε) - 1)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hC_tend
    filter_upwards [Ioc_mem_nhdsGT (inv_pos.mpr (by positivity : (0 : ℝ) < d))] with ε hε
    obtain ⟨hm1, hgt, hle⟩ := scaleIndex_spec hd hε.1 hε.2
    set m : ℕ := ⌊Real.log (1 / ε) / Real.log d⌋₊
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hsum_one : (freedomCount S m : ℝ) / (m : ℝ) + (freedomCount Sᶜ m : ℝ) / (m : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, freedomCount_add_compl S m, div_self hm_pos.ne']
    have h1 := abs_minkowskiLogRatio_baseSet_sub_le hd S hm1 hgt hle
    have h2 := abs_minkowskiLogRatio_baseSet_sub_le hd Sᶜ hm1 hgt hle
    rw [Real.norm_eq_abs, ← hsum_one]
    have heq : (minkowskiLogRatio (baseSet d S) ε + minkowskiLogRatio (baseSet d Sᶜ) ε) -
        ((freedomCount S m : ℝ) / (m : ℝ) + (freedomCount Sᶜ m : ℝ) / (m : ℝ)) =
        (minkowskiLogRatio (baseSet d S) ε - (freedomCount S m : ℝ) / (m : ℝ)) +
          (minkowskiLogRatio (baseSet d Sᶜ) ε - (freedomCount Sᶜ m : ℝ) / (m : ℝ)) := by ring
    rw [heq]; exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [C]; ring))
  simpa only [add_sub_cancel, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hsub

/-- For every base `2 ≤ d` and digit-index set `S : Set ℕ`, the Cartesian product
`euclideanProdSet (baseSet d S) (baseSet d Sᶜ)` has standard Minkowski dimension `1`. -/
theorem hasMinkowskiDim_euclideanProdSet_baseSet {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    HasMinkowskiDim (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) 1 := by
  have hd0 : 0 < d := by omega
  have hA := isBounded_baseSet d S; have hB := isBounded_baseSet d Sᶜ
  have hneA := nonempty_baseSet hd0 S; have hneB := nonempty_baseSet hd0 Sᶜ
  rw [hasMinkowskiDim_iff_tendsto_dyadicLogRatio (isBounded_euclideanProdSet hA hB)
    (nonempty_euclideanProdSet hneA hneB)]
  have hfn : dyadicLogRatio (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) =
      fun ε ↦ (dyadicLogRatio (baseSet d S) ε - minkowskiLogRatio (baseSet d S) ε) +
        (dyadicLogRatio (baseSet d Sᶜ) ε - minkowskiLogRatio (baseSet d Sᶜ) ε) +
        (minkowskiLogRatio (baseSet d S) ε + minkowskiLogRatio (baseSet d Sᶜ) ε) := by
    ext ε; rw [dyadicLogRatio_euclideanProdSet hA hB hneA hneB ε]; ring
  rw [hfn]
  simpa only [add_zero, zero_add] using
    ((tendsto_dyadicLogRatio_sub_minkowskiLogRatio hA hneA).add
      (tendsto_dyadicLogRatio_sub_minkowskiLogRatio hB hneB)).add
      (tendsto_minkowskiLogRatio_baseSet_add_compl hd S)

/-- For `2 ≤ d` and `S : Set ℕ`, `minkowskiDim (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) = 1`.
-/
theorem minkowskiDim_euclideanProdSet_baseSet {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    minkowskiDim (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) = 1 :=
  (hasMinkowskiDim_euclideanProdSet_baseSet hd S).minkowskiDim_eq

/-- For `2 ≤ d` and `S : Set ℕ`,
`upperMinkowskiDim (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) = 1`. -/
theorem upperMinkowskiDim_euclideanProdSet_baseSet {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    upperMinkowskiDim (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) = 1 :=
  (hasMinkowskiDim_euclideanProdSet_baseSet hd S).upperMinkowskiDim_eq

/-- Covering dimension evaluation
`minkowskiCoverDim (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) = 1` for `2 ≤ d` and `S : Set ℕ`.
-/
theorem minkowskiCoverDim_euclideanProdSet_baseSet {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    minkowskiCoverDim (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) = 1 := by
  have hd0 : 0 < d := by omega
  rw [minkowskiCoverDim_eq_upperMinkowskiDim_euclidean
    (isBounded_euclideanProdSet (isBounded_baseSet d S) (isBounded_baseSet d Sᶜ))
    (nonempty_euclideanProdSet (nonempty_baseSet hd0 S) (nonempty_baseSet hd0 Sᶜ)),
    upperMinkowskiDim_euclideanProdSet_baseSet hd S]

/-- Fiber covering inequality `ballCoverNumber A ε ≤ ballCoverNumber (euclideanProdSet A B) ε` for
bounded `A ⊆ ℝᵐ`, nonempty bounded `B ⊆ ℝⁿ`, and `0 < ε`. -/
theorem ballCoverNumber_le_euclideanProdSet_left {m n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) (hneB : B.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ballCoverNumber A ε ≤ ballCoverNumber (euclideanProdSet A B) ε := by
  classical
  obtain ⟨b₀, hb₀⟩ := hneB
  obtain ⟨C, hC_card, hC_cov, -⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber
    (hasFiniteUpperBoxDim_of_isBounded_euclidean (isBounded_euclideanProdSet hA hB)).totallyBounded
    hε
  obtain ⟨-, -, -, hminA⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber
    (hasFiniteUpperBoxDim_of_isBounded_euclidean hA).totallyBounded hε
  let proj : EuclideanSpace ℝ (Fin (m + n)) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ ((euclideanProdEquiv m n).symm z).ofLp.1
  have hcovA : A ⊆ ⋃ x ∈ C.image proj, Metric.closedBall x ε := fun a ha ↦ by
    let z : EuclideanSpace ℝ (Fin (m + n)) := euclideanProdEquiv m n (WithLp.toLp 2 (a, b₀))
    have hz : z ∈ euclideanProdSet A B := by
      rw [euclideanProdSet_eq_image]
      exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ ⟨ha, hb₀⟩)
    obtain ⟨c, hcC, hzc⟩ := Set.mem_iUnion₂.mp (hC_cov hz)
    refine Set.mem_iUnion₂.mpr ⟨proj c, Finset.mem_image_of_mem proj hcC, ?_⟩
    rw [Metric.mem_closedBall] at hzc ⊢
    have hproj_z : proj z = a := by simp [proj, z]
    calc dist a (proj c)
      _ = dist (proj z) (proj c) := by rw [hproj_z]
      _ ≤ dist ((euclideanProdEquiv m n).symm z) ((euclideanProdEquiv m n).symm c) := by
          rw [WithLp.prod_dist_eq_of_L2]
          exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      _ = dist z c := (euclideanProdEquiv m n).symm.dist_map z c
      _ ≤ ε := hzc
  exact (hminA _ hcovA).trans (Finset.card_image_le.trans_eq hC_card)

/-- Orthogonal projection of `EuclideanSpace ℝ (Fin (1 + 1))` onto the diagonal line `y = x`,
sending `(x, y)` to `((x + y) / 2, (x + y) / 2)`. -/
noncomputable def diagOrthogonalProj (z : EuclideanSpace ℝ (Fin (1 + 1))) :
    EuclideanSpace ℝ (Fin (1 + 1)) :=
  WithLp.toLp 2 (fun _ ↦ (z.ofLp 0 + z.ofLp 1) / 2)

/-- Definitional unfolding of `diagOrthogonalProj`. -/
theorem diagOrthogonalProj_def (z : EuclideanSpace ℝ (Fin (1 + 1))) :
    diagOrthogonalProj z = WithLp.toLp 2 (fun _ ↦ (z.ofLp 0 + z.ofLp 1) / 2) := rfl

@[simp]
theorem diagOrthogonalProj_apply (z : EuclideanSpace ℝ (Fin (1 + 1))) (i : Fin (1 + 1)) :
    (diagOrthogonalProj z).ofLp i = (z.ofLp 0 + z.ofLp 1) / 2 := rfl

/-- Orthogonal projection onto the line `y = x` is `1`-Lipschitz (distance-nonincreasing). -/
theorem lipschitzWith_one_diagOrthogonalProj : LipschitzWith 1 diagOrthogonalProj := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, diagOrthogonalProj_apply]
  change ((z₁.ofLp 0 + z₁.ofLp 1) / 2 - (z₂.ofLp 0 + z₂.ofLp 1) / 2) ^ 2 +
      ((z₁.ofLp 0 + z₁.ofLp 1) / 2 - (z₂.ofLp 0 + z₂.ofLp 1) / 2) ^ 2 ≤
    (z₁.ofLp 0 - z₂.ofLp 0) ^ 2 + (z₁.ofLp 1 - z₂.ofLp 1) ^ 2
  nlinarith [sq_nonneg ((z₁.ofLp 0 - z₂.ofLp 0) - (z₁.ofLp 1 - z₂.ofLp 1))]

/-- The image of `euclideanProdSet (baseSet d S) (baseSet d Sᶜ)` under `diagOrthogonalProj`
is the diagonal segment from `(0, 0)` to `(1 / 2, 1 / 2)` for `2 ≤ d` and `S : Set ℕ`. -/
theorem image_diagOrthogonalProj_euclideanProdSet_baseSet {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    diagOrthogonalProj '' euclideanProdSet (baseSet d S) (baseSet d Sᶜ) =
      segment ℝ (0 : EuclideanSpace ℝ (Fin (1 + 1)))
        (WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))) := by
  let p₁ : EuclideanSpace ℝ (Fin (1 + 1)) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  rw [segment_eq_image ℝ (0 : EuclideanSpace ℝ (Fin (1 + 1))) p₁]
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_euclideanProdSet_iff] at hz
    have hz_sum : z.ofLp 0 + z.ofLp 1 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← baseSet_sum_real_eq_Icc hd S]; exact ⟨_, hz.1, _, hz.2, rfl⟩
    refine ⟨z.ofLp 0 + z.ofLp 1, hz_sum, ?_⟩
    apply WithLp.ofLp_injective 2; ext i; simp only [smul_zero, zero_add]
    change (z.ofLp 0 + z.ofLp 1) * (1 / 2 : ℝ) = (z.ofLp 0 + z.ofLp 1) / 2; ring
  · rintro ⟨t, ht, rfl⟩
    rw [← baseSet_sum_real_eq_Icc hd S] at ht
    obtain ⟨x, hx, y, hy, hxy⟩ := ht
    let z : EuclideanSpace ℝ (Fin (1 + 1)) := euclideanProdEquiv 1 1 (WithLp.toLp 2 (x, y))
    have hz : z ∈ euclideanProdSet (baseSet d S) (baseSet d Sᶜ) := by
      rw [euclideanProdSet_eq_image]
      exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ ⟨hx, hy⟩)
    refine ⟨z, hz, ?_⟩
    have hz0 : z.ofLp 0 = x.ofLp 0 := euclideanProdEquiv_apply_castAdd (WithLp.toLp 2 (x, y)) 0
    have hz1 : z.ofLp 1 = y.ofLp 0 := euclideanProdEquiv_apply_natAdd (WithLp.toLp 2 (x, y)) 0
    apply WithLp.ofLp_injective 2; ext i; simp only [smul_zero, zero_add]
    change (z.ofLp 0 + z.ofLp 1) / 2 = t * (1 / 2 : ℝ); rw [hz0, hz1, hxy]; ring

/-- For every base `2 ≤ d` and digit-index set `S : Set ℕ`,
`dimH (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) = 1`. -/
theorem dimH_euclideanProdSet_baseSet {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    dimH (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) = 1 := by
  refine le_antisymm ?_ ?_
  · calc dimH (euclideanProdSet (baseSet d S) (baseSet d Sᶜ))
      _ ≤ ENNReal.ofReal
            (upperMinkowskiDim (euclideanProdSet (baseSet d S) (baseSet d Sᶜ))) :=
          dimH_le_upperMinkowskiDim_euclidean
            (isBounded_euclideanProdSet (isBounded_baseSet d S) (isBounded_baseSet d Sᶜ))
      _ = 1 := by rw [upperMinkowskiDim_euclideanProdSet_baseSet hd S, ENNReal.ofReal_one]
  · let p₁ : EuclideanSpace ℝ (Fin (1 + 1)) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    have hp₁_ne : (0 : EuclideanSpace ℝ (Fin (1 + 1))) ≠ p₁ := fun h ↦ by
      have h0 : (0 : ℝ) = 1 / 2 := congrArg (fun w ↦ w.ofLp 0) h
      norm_num at h0
    calc (1 : ℝ≥0∞)
      _ = dimH (segment ℝ (0 : EuclideanSpace ℝ (Fin (1 + 1))) p₁) :=
          (Real.dimH_segment hp₁_ne).symm
      _ = dimH (diagOrthogonalProj '' euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) := by
          rw [image_diagOrthogonalProj_euclideanProdSet_baseSet hd S]
      _ ≤ dimH (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) :=
          lipschitzWith_one_diagOrthogonalProj.dimH_image_le _

/-- For every free ultrafilter `Q`, positive sequence `ε → 0`, base `2 ≤ d`, and `S : Set ℕ`,
`nonstdMinkowskiDim Q ε (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) = 1`. -/
theorem nonstdMinkowskiDim_euclideanProdSet_baseSet {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    nonstdMinkowskiDim Q ε (euclideanProdSet (baseSet d S) (baseSet d Sᶜ)) = 1 :=
  (hasMinkowskiDim_euclideanProdSet_baseSet hd S).nonstdMinkowskiDim_eq hQ hε_pos hε_zero
    (isBounded_euclideanProdSet (isBounded_baseSet d S) (isBounded_baseSet d Sᶜ))

/-- Exact nonstandard Minkowski dimension sum identity
`nonstdMinkowskiDim Q ε (baseSet d S) + nonstdMinkowskiDim Q ε (baseSet d Sᶜ) = 1` along any free
ultrafilter `Q` and positive `ε → 0`. -/
theorem nonstdMinkowskiDim_baseSet_add_compl {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    nonstdMinkowskiDim Q ε (baseSet d S) + nonstdMinkowskiDim Q ε (baseSet d Sᶜ) = 1 := by
  have hd0 : 0 < d := by omega
  rw [← nonstdMinkowskiDim_euclideanProdSet hQ hε_pos hε_zero
    (isBounded_baseSet d S) (isBounded_baseSet d Sᶜ)
    (nonempty_baseSet hd0 S) (nonempty_baseSet hd0 Sᶜ)]
  exact nonstdMinkowskiDim_euclideanProdSet_baseSet hQ hε_pos hε_zero hd S

/-- Complementary nonstandard Minkowski dimension identity
`nonstdMinkowskiDim Q ε (baseSet d Sᶜ) = 1 - nonstdMinkowskiDim Q ε (baseSet d S)` regardless of
the free ultrafilter `Q` and positive scale sequence `ε → 0`. -/
theorem nonstdMinkowskiDim_baseSet_compl {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    nonstdMinkowskiDim Q ε (baseSet d Sᶜ) = 1 - nonstdMinkowskiDim Q ε (baseSet d S) := by
  linarith [nonstdMinkowskiDim_baseSet_add_compl hQ hε_pos hε_zero hd S]

end ProductSetDimensions

/-! ### Explicit Oscillating Block Partition and Non-Product-Summability Counterexample -/

section FalconerBlockPartition

/-- Cumulative `(A, B)` endpoint pairs for the alternating Falconer block partition. -/
def falconerBlockEnds : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | n + 1 =>
    let b := (falconerBlockEnds n).2
    let a := (n + 2) * b
    (a, (n + 2) * a)

/-- Cumulative endpoint `falconerBlockEndA k` at the end of block `A_{k+1}`. -/
def falconerBlockEndA (k : ℕ) : ℕ := (falconerBlockEnds k).1

/-- Cumulative endpoint `falconerBlockEndB k` at the end of block `B_{k+1}`. -/
def falconerBlockEndB (k : ℕ) : ℕ := (falconerBlockEnds k).2

/-- Definitional unfolding of `falconerBlockEndA`. -/
theorem falconerBlockEndA_def (k : ℕ) : falconerBlockEndA k = (falconerBlockEnds k).1 := rfl

/-- Definitional unfolding of `falconerBlockEndB`. -/
theorem falconerBlockEndB_def (k : ℕ) : falconerBlockEndB k = (falconerBlockEnds k).2 := rfl

@[simp] theorem falconerBlockEndA_zero : falconerBlockEndA 0 = 1 := rfl
@[simp] theorem falconerBlockEndB_zero : falconerBlockEndB 0 = 2 := rfl
@[simp] theorem falconerBlockEndA_succ (n : ℕ) :
    falconerBlockEndA (n + 1) = (n + 2) * falconerBlockEndB n := rfl
@[simp] theorem falconerBlockEndB_succ (n : ℕ) :
    falconerBlockEndB (n + 1) = (n + 2) * falconerBlockEndA (n + 1) := rfl

private lemma falconerBlockEnd_strict_lt :
    ∀ k : ℕ, 0 < falconerBlockEndA k ∧ falconerBlockEndA k < falconerBlockEndB k ∧
      (∀ n, falconerBlockEndB n < falconerBlockEndA (n + 1)) := by
  intro k
  have hpos : ∀ m : ℕ, 0 < falconerBlockEndA m ∧ falconerBlockEndA m < falconerBlockEndB m :=
    fun m ↦ by
      induction m with
      | zero => decide
      | succ m ih =>
        have hb : 0 < falconerBlockEndB m := lt_trans ih.1 ih.2
        have ha : 0 < (m + 2) * falconerBlockEndB m := Nat.mul_pos (Nat.succ_pos _) hb
        simp only [falconerBlockEndA_succ, falconerBlockEndB_succ]
        exact ⟨ha, lt_mul_of_one_lt_left ha (by omega)⟩
  refine ⟨(hpos k).1, (hpos k).2, fun n ↦ ?_⟩
  have hb : 0 < falconerBlockEndB n := lt_trans (hpos n).1 (hpos n).2
  rw [falconerBlockEndA_succ]; exact lt_mul_of_one_lt_left hb (by omega)

private lemma strictMono_falconerBlockEndA : StrictMono falconerBlockEndA :=
  strictMono_nat_of_lt_succ fun n ↦
    lt_trans (falconerBlockEnd_strict_lt n).2.1 ((falconerBlockEnd_strict_lt 0).2.2 n)

private lemma strictMono_falconerBlockEndB : StrictMono falconerBlockEndB :=
  strictMono_nat_of_lt_succ fun n ↦
    lt_trans ((falconerBlockEnd_strict_lt 0).2.2 n) (falconerBlockEnd_strict_lt (n + 1)).2.1

/-- The `k`-th `A`-block (`0`-indexed interval corresponding to `A_{k+1}`). -/
def falconerBlockA : ℕ → Set ℕ
  | 0 => Set.Ico 0 (falconerBlockEndA 0)
  | n + 1 => Set.Ico (falconerBlockEndB n) (falconerBlockEndA (n + 1))

/-- The `k`-th `B`-block (`0`-indexed interval corresponding to `B_{k+1}`). -/
def falconerBlockB (k : ℕ) : Set ℕ := Set.Ico (falconerBlockEndA k) (falconerBlockEndB k)

/-- Definitional unfolding of `falconerBlockB`. -/
theorem falconerBlockB_def (k : ℕ) :
    falconerBlockB k = Set.Ico (falconerBlockEndA k) (falconerBlockEndB k) := rfl

/-- Initial `A`-block `falconerBlockA 0 = [0, 1)` (0-indexed version of `A₁ = {1}`). -/
theorem falconerBlockA_zero : falconerBlockA 0 = Set.Ico 0 1 := rfl

/-- Initial `B`-block `falconerBlockB 0 = [1, 2)` (0-indexed version of `B₁ = {2}`). -/
theorem falconerBlockB_zero : falconerBlockB 0 = Set.Ico 1 2 := rfl

/-- Second `A`-block `falconerBlockA 1 = [2, 4)` (0-indexed version of `A₂ = {3, 4}`). -/
theorem falconerBlockA_one : falconerBlockA 1 = Set.Ico 2 4 := rfl

/-- Second `B`-block `falconerBlockB 1 = [4, 8)` (0-indexed version of `B₂ = {5, 6, 7, 8}`). -/
theorem falconerBlockB_one : falconerBlockB 1 = Set.Ico 4 8 := rfl

/-- Order-connectedness of `falconerBlockA k` in `ℕ`. -/
theorem ordConnected_falconerBlockA (k : ℕ) : Set.OrdConnected (falconerBlockA k) := by
  cases k <;> exact Set.ordConnected_Ico

/-- Order-connectedness of `falconerBlockB k` in `ℕ`. -/
theorem ordConnected_falconerBlockB (k : ℕ) : Set.OrdConnected (falconerBlockB k) :=
  Set.ordConnected_Ico

private lemma ncard_Ico_nat (a b : ℕ) : (Set.Ico a b).ncard = b - a := by
  rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]

private lemma biUnion_falconerBlocks_eq_Iio :
    ∀ n : ℕ, (⋃ i ≤ n, (falconerBlockA i ∪ falconerBlockB i)) = Set.Ico 0 (falconerBlockEndB n)
  | 0 => by ext x; simp [falconerBlockA, falconerBlockB]
  | n + 1 => by
    have hsplit : (⋃ i ≤ n + 1, (falconerBlockA i ∪ falconerBlockB i)) =
        (⋃ i ≤ n, (falconerBlockA i ∪ falconerBlockB i)) ∪
          (falconerBlockA (n + 1) ∪ falconerBlockB (n + 1)) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]; constructor
      · rintro ⟨i, hi, hx⟩; rcases Nat.of_le_succ hi with hle | rfl
        · exact Or.inl ⟨i, hle, hx⟩
        · exact Or.inr hx
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, Nat.le_succ_of_le hi, hx⟩
        · exact ⟨n + 1, le_rfl, hx⟩
    rw [hsplit, biUnion_falconerBlocks_eq_Iio n]
    have h1 := (falconerBlockEnd_strict_lt 0).2.2 n
    have h2 := (falconerBlockEnd_strict_lt (n + 1)).2.1
    ext x; simp only [falconerBlockA, falconerBlockB, Set.mem_union, Set.mem_Ico]; omega

/-- Exact block-length recurrence `|A_{n+2}| = (n + 1) * |⋃_{i≤n} (A_{i+1} ∪ B_{i+1})|`. -/
theorem ncard_falconerBlockA_succ (n : ℕ) :
    (falconerBlockA (n + 1)).ncard =
      (n + 1) * (⋃ i ≤ n, (falconerBlockA i ∪ falconerBlockB i)).ncard := by
  rw [biUnion_falconerBlocks_eq_Iio n]
  change (Set.Ico (falconerBlockEndB n) (falconerBlockEndA (n + 1))).ncard = _
  rw [ncard_Ico_nat, ncard_Ico_nat, Nat.sub_zero, falconerBlockEndA_succ]
  have h : (n + 2) * falconerBlockEndB n =
      (n + 1) * falconerBlockEndB n + falconerBlockEndB n := by ring
  omega

/-- Exact block-length recurrence
`|B_{n+2}| = (n + 1) * |(⋃_{i≤n} (A_{i+1} ∪ B_{i+1})) ∪ A_{n+2}|`. -/
theorem ncard_falconerBlockB_succ (n : ℕ) :
    (falconerBlockB (n + 1)).ncard = (n + 1) *
      ((⋃ i ≤ n, (falconerBlockA i ∪ falconerBlockB i)) ∪ falconerBlockA (n + 1)).ncard := by
  have hunion : (⋃ i ≤ n, (falconerBlockA i ∪ falconerBlockB i)) ∪ falconerBlockA (n + 1) =
      Set.Ico 0 (falconerBlockEndA (n + 1)) := by
    rw [biUnion_falconerBlocks_eq_Iio n]; have h1 := (falconerBlockEnd_strict_lt 0).2.2 n
    ext x; simp only [falconerBlockA, Set.mem_union, Set.mem_Ico]; omega
  rw [hunion, falconerBlockB_def, ncard_Ico_nat, ncard_Ico_nat, Nat.sub_zero,
    falconerBlockEndB_succ]
  have h : (n + 2) * falconerBlockEndA (n + 1) =
      (n + 1) * falconerBlockEndA (n + 1) + falconerBlockEndA (n + 1) := by ring
  omega

/-- Disjointness between every `A`-block and every `B`-block. -/
theorem disjoint_falconerBlockA_falconerBlockB (i j : ℕ) :
    Disjoint (falconerBlockA i) (falconerBlockB j) := by
  rw [Set.disjoint_left]; intro x hxi hxj; rw [falconerBlockB_def, Set.mem_Ico] at hxj
  cases i with
  | zero =>
    simp only [falconerBlockA, falconerBlockEndA_zero, Set.mem_Ico] at hxi
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [falconerBlockEndA_zero] at hxj; omega
    · have hlt := strictMono_falconerBlockEndA hj; simp only [falconerBlockEndA_zero] at hlt; omega
  | succ i =>
    simp only [falconerBlockA, Set.mem_Ico] at hxi
    rcases lt_trichotomy j (i + 1) with hlt | rfl | hgt
    · have hle := strictMono_falconerBlockEndB.monotone (Nat.le_of_lt_succ hlt); omega
    · omega
    · have hle := strictMono_falconerBlockEndA hgt; omega

/-- The union of all alternating blocks `falconerBlockA k` and `falconerBlockB k` exhausts `ℕ`. -/
theorem iUnion_falconerBlockA_union_iUnion_falconerBlockB :
    (⋃ k : ℕ, falconerBlockA k) ∪ (⋃ k : ℕ, falconerBlockB k) = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
  have hgrow : ∀ n : ℕ, n < falconerBlockEndB n := fun n ↦ by
    induction n with
    | zero => decide
    | succ n ih =>
      have hstep : falconerBlockEndB n < falconerBlockEndB (n + 1) :=
        strictMono_falconerBlockEndB (Nat.lt_succ_self n)
      omega
  have hmem : x ∈ ⋃ i ≤ x, (falconerBlockA i ∪ falconerBlockB i) := by
    rw [biUnion_falconerBlocks_eq_Iio x]; exact ⟨Nat.zero_le x, hgrow x⟩
  rcases Set.mem_iUnion₂.mp hmem with ⟨k, -, hxk | hxk⟩
  · exact Or.inl ⟨k, hxk⟩
  · exact Or.inr ⟨k, hxk⟩

/-- Total `A`-digit index set `⋃ k : ℕ, falconerBlockA k` for the oscillating block partition. -/
def falconerIndexSet : Set ℕ := ⋃ k : ℕ, falconerBlockA k

/-- Definitional unfolding of `falconerIndexSet`. -/
theorem falconerIndexSet_def : falconerIndexSet = ⋃ k : ℕ, falconerBlockA k := rfl

/-- The complement of `falconerIndexSet` equals `⋃ k : ℕ, falconerBlockB k`. -/
theorem compl_falconerIndexSet : falconerIndexSetᶜ = ⋃ k : ℕ, falconerBlockB k := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx hxA ↦ ?_⟩
  · have huniv : x ∈ (⋃ k : ℕ, falconerBlockA k) ∪ (⋃ k : ℕ, falconerBlockB k) := by
      rw [iUnion_falconerBlockA_union_iUnion_falconerBlockB]; exact Set.mem_univ x
    exact huniv.resolve_left hx
  · obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx; obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxA
    exact Set.disjoint_left.mp (disjoint_falconerBlockA_falconerBlockB i j) hxi hxj

/-- Lower bound `(n / (n + 1)) * m ≤ f_A(m)` at `m = falconerBlockEndA n`. -/
theorem le_freedomCount_falconerIndexSet_blockEndA (n : ℕ) :
    (n : ℝ) / ((n : ℝ) + 1) * (falconerBlockEndA n : ℝ) ≤
      (freedomCount falconerIndexSet (falconerBlockEndA n) : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    have hsub : falconerBlockA (n + 1) ⊆
        falconerIndexSet ∩ Set.Iio (falconerBlockEndA (n + 1)) :=
      fun x hx ↦ ⟨Set.mem_iUnion.mpr ⟨n + 1, hx⟩, hx.2⟩
    have hcard_le := Set.ncard_le_ncard hsub ((Set.finite_Iio _).subset Set.inter_subset_right)
    have hcard_eq : (falconerBlockA (n + 1)).ncard = (n + 1) * falconerBlockEndB n := by
      change (Set.Ico (falconerBlockEndB n) (falconerBlockEndA (n + 1))).ncard = _
      rw [ncard_Ico_nat, falconerBlockEndA_succ]
      have h : (n + 2) * falconerBlockEndB n =
          (n + 1) * falconerBlockEndB n + falconerBlockEndB n := by ring
      omega
    have hreal : ((n : ℝ) + 1) * (falconerBlockEndB n : ℝ) ≤
        (freedomCount falconerIndexSet (falconerBlockEndA (n + 1)) : ℝ) := by
      exact_mod_cast (hcard_eq ▸ hcard_le)
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcancel : (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) *
        (falconerBlockEndA (n + 1) : ℝ) = ((n : ℝ) + 1) * (falconerBlockEndB n : ℝ) := by
      rw [falconerBlockEndA_succ]; push_cast; field_simp [hn2_pos.ne']; ring
    linarith

/-- Upper bound `f_B(m) ≤ m / (n + 1)` at `m = falconerBlockEndA n`. -/
theorem freedomCount_compl_falconerIndexSet_blockEndA_le (n : ℕ) :
    (freedomCount falconerIndexSetᶜ (falconerBlockEndA n) : ℝ) ≤
      (falconerBlockEndA n : ℝ) / ((n : ℝ) + 1) := by
  have hsum : (freedomCount falconerIndexSet (falconerBlockEndA n) : ℝ) +
      (freedomCount falconerIndexSetᶜ (falconerBlockEndA n) : ℝ) = (falconerBlockEndA n : ℝ) := by
    exact_mod_cast freedomCount_add_compl falconerIndexSet (falconerBlockEndA n)
  have hlo := le_freedomCount_falconerIndexSet_blockEndA n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (falconerBlockEndA n : ℝ) - (n : ℝ) / ((n : ℝ) + 1) * (falconerBlockEndA n : ℝ) =
      (falconerBlockEndA n : ℝ) / ((n : ℝ) + 1) := by field_simp [hn1_pos.ne']; ring
  linarith

private lemma freedomCount_falconerIndexSet_blockEndB_le_succ (n : ℕ) :
    (freedomCount falconerIndexSet (falconerBlockEndB (n + 1)) : ℝ) ≤
      (falconerBlockEndB (n + 1) : ℝ) / ((n : ℝ) + 2) := by
  have hsub : falconerBlockB (n + 1) ⊆
      falconerIndexSetᶜ ∩ Set.Iio (falconerBlockEndB (n + 1)) := fun x hx ↦ by
    rw [compl_falconerIndexSet]; exact ⟨Set.mem_iUnion.mpr ⟨n + 1, hx⟩, hx.2⟩
  have hcard_le := Set.ncard_le_ncard hsub ((Set.finite_Iio _).subset Set.inter_subset_right)
  have hcard_eq : (falconerBlockB (n + 1)).ncard = (n + 1) * falconerBlockEndA (n + 1) := by
    rw [falconerBlockB_def, ncard_Ico_nat, falconerBlockEndB_succ]
    have h : (n + 2) * falconerBlockEndA (n + 1) =
        (n + 1) * falconerBlockEndA (n + 1) + falconerBlockEndA (n + 1) := by ring
    omega
  have hreal : ((n : ℝ) + 1) * (falconerBlockEndA (n + 1) : ℝ) ≤
      (freedomCount falconerIndexSetᶜ (falconerBlockEndB (n + 1)) : ℝ) := by
    exact_mod_cast (hcard_eq ▸ hcard_le)
  have hsum : (freedomCount falconerIndexSet (falconerBlockEndB (n + 1)) : ℝ) +
      (freedomCount falconerIndexSetᶜ (falconerBlockEndB (n + 1)) : ℝ) =
      (falconerBlockEndB (n + 1) : ℝ) := by
    exact_mod_cast freedomCount_add_compl falconerIndexSet (falconerBlockEndB (n + 1))
  have hb_eq : (falconerBlockEndB (n + 1) : ℝ) = ((n : ℝ) + 1) * (falconerBlockEndA (n + 1) : ℝ) +
      (falconerBlockEndA (n + 1) : ℝ) := by rw [falconerBlockEndB_succ]; push_cast; ring
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdiv : (falconerBlockEndB (n + 1) : ℝ) / ((n : ℝ) + 2) =
      (falconerBlockEndA (n + 1) : ℝ) := by
    rw [falconerBlockEndB_succ]; push_cast; exact mul_div_cancel_left₀ _ hn2_pos.ne'
  linarith

/-- Along `m_n = falconerBlockEndA n`, the `A`-freedom density tends to `1`. -/
theorem tendsto_freedomCount_div_blockEndA :
    Filter.Tendsto (fun n : ℕ ↦ (freedomCount falconerIndexSet (falconerBlockEndA n) : ℝ) /
      (falconerBlockEndA n : ℝ)) Filter.atTop (𝓝 1) := by
  have hlo : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) ≤
      (freedomCount falconerIndexSet (falconerBlockEndA n) : ℝ) / (falconerBlockEndA n : ℝ) :=
    fun n ↦ (le_div_iff₀ (Nat.cast_pos.mpr (falconerBlockEnd_strict_lt n).1)).mpr
      (le_freedomCount_falconerIndexSet_blockEndA n)
  have hhi : ∀ n : ℕ, (freedomCount falconerIndexSet (falconerBlockEndA n) : ℝ) /
      (falconerBlockEndA n : ℝ) ≤ 1 :=
    fun n ↦ (div_le_one (Nat.cast_pos.mpr (falconerBlockEnd_strict_lt n).1)).mpr
      (by exact_mod_cast freedomCount_le _ _)
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds))
  rw [sub_zero] at h1
  have htend_lo : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 1) :=
    h1.congr' (Filter.Eventually.of_forall fun n ↦ by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]; ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le htend_lo tendsto_const_nhds hlo hhi

/-- Along `n_k = falconerBlockEndB (k + 1)`, the `A`-freedom density tends to `0`. -/
theorem tendsto_freedomCount_div_blockEndB_succ :
    Filter.Tendsto (fun n : ℕ ↦ (freedomCount falconerIndexSet (falconerBlockEndB (n + 1)) : ℝ) /
      (falconerBlockEndB (n + 1) : ℝ)) Filter.atTop (𝓝 0) := by
  have hhi : ∀ n : ℕ, (freedomCount falconerIndexSet (falconerBlockEndB (n + 1)) : ℝ) /
      (falconerBlockEndB (n + 1) : ℝ) ≤ 1 / ((n : ℝ) + 2) := fun n ↦ by
    have hb_pos : (0 : ℝ) < falconerBlockEndB (n + 1) := Nat.cast_pos.mpr
      (lt_trans (falconerBlockEnd_strict_lt (n + 1)).1 (falconerBlockEnd_strict_lt (n + 1)).2.1)
    rw [div_le_iff₀ hb_pos]
    simpa [div_eq_mul_inv, mul_comm] using freedomCount_falconerIndexSet_blockEndB_le_succ n
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds))
    (fun _ ↦ by positivity) hhi

private lemma tendsto_blockEndB_succ_atTop :
    Filter.Tendsto (fun k : ℕ ↦ falconerBlockEndB (k + 1)) Filter.atTop Filter.atTop :=
  (strictMono_falconerBlockEndB.comp (fun _ _ h ↦ Nat.add_lt_add_right h 1)).tendsto_atTop

private lemma tendsto_compl_freedomCount_div {S : Set ℕ} {u : ℕ → ℕ} (hu : ∀ k, 0 < u k) {L : ℝ}
    (h : Filter.Tendsto (fun k ↦ (freedomCount S (u k) : ℝ) / (u k : ℝ)) Filter.atTop (𝓝 L)) :
    Filter.Tendsto (fun k ↦ (freedomCount Sᶜ (u k) : ℝ) / (u k : ℝ)) Filter.atTop (𝓝 (1 - L)) := by
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub h).congr' (Filter.Eventually.of_forall fun k ↦ ?_)
  have hpos : (0 : ℝ) < u k := Nat.cast_pos.mpr (hu k)
  have hsum : (freedomCount S (u k) : ℝ) + (freedomCount Sᶜ (u k) : ℝ) = (u k : ℝ) := by
    exact_mod_cast freedomCount_add_compl S (u k)
  field_simp [hpos.ne']; linarith

/-- The explicit base-`d` generalized Falconer set `A = baseSet d falconerIndexSet`. -/
def falconerSetA (d : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) := baseSet d falconerIndexSet

/-- The explicit complementary base-`d` generalized Falconer set
`B = baseSet d falconerIndexSetᶜ`. -/
def falconerSetB (d : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) := baseSet d falconerIndexSetᶜ

/-- Definitional unfolding of `falconerSetA`. -/
theorem falconerSetA_def (d : ℕ) : falconerSetA d = baseSet d falconerIndexSet := rfl

/-- Definitional unfolding of `falconerSetB`. -/
theorem falconerSetB_def (d : ℕ) : falconerSetB d = baseSet d falconerIndexSetᶜ := rfl

/-- `falconerSetB d` coincides with `baseSet d (⋃ k, falconerBlockB k)`. -/
theorem falconerSetB_eq_baseSet_iUnion_blockB (d : ℕ) :
    falconerSetB d = baseSet d (⋃ k : ℕ, falconerBlockB k) := by
  rw [falconerSetB_def, compl_falconerIndexSet]

/-- For `2 ≤ d`, `lowerMinkowskiDim (falconerSetA d) = 0`. -/
theorem lowerMinkowskiDim_falconerSetA {d : ℕ} (hd : 2 ≤ d) :
    lowerMinkowskiDim (falconerSetA d) = 0 :=
  lowerMinkowskiDim_baseSet_eq_zero_of_subseq hd tendsto_blockEndB_succ_atTop
    tendsto_freedomCount_div_blockEndB_succ

/-- For `2 ≤ d`, `upperMinkowskiDim (falconerSetA d) = 1`. -/
theorem upperMinkowskiDim_falconerSetA {d : ℕ} (hd : 2 ≤ d) :
    upperMinkowskiDim (falconerSetA d) = 1 :=
  upperMinkowskiDim_baseSet_eq_one_of_subseq hd
    strictMono_falconerBlockEndA.tendsto_atTop tendsto_freedomCount_div_blockEndA

/-- For `2 ≤ d`, `dimH (falconerSetA d) = 0`. -/
theorem dimH_falconerSetA {d : ℕ} (hd : 2 ≤ d) : dimH (falconerSetA d) = 0 :=
  dimH_baseSet_eq_zero_of_subseq hd tendsto_blockEndB_succ_atTop
    tendsto_freedomCount_div_blockEndB_succ

/-- For `2 ≤ d`, `falconerSetA d` does not possess a standard Minkowski dimension. -/
theorem not_exists_hasMinkowskiDim_falconerSetA {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ α : ℝ, HasMinkowskiDim (falconerSetA d) α := fun ⟨_, hα⟩ ↦ by
  linarith [hα.lowerMinkowskiDim_eq.symm.trans (lowerMinkowskiDim_falconerSetA hd),
    hα.upperMinkowskiDim_eq.symm.trans (upperMinkowskiDim_falconerSetA hd)]

/-- For `2 ≤ d`, `lowerMinkowskiDim (falconerSetB d) = 0`. -/
theorem lowerMinkowskiDim_falconerSetB {d : ℕ} (hd : 2 ≤ d) :
    lowerMinkowskiDim (falconerSetB d) = 0 :=
  lowerMinkowskiDim_baseSet_eq_zero_of_subseq hd strictMono_falconerBlockEndA.tendsto_atTop <| by
    simpa using tendsto_compl_freedomCount_div (fun k ↦ (falconerBlockEnd_strict_lt k).1)
      tendsto_freedomCount_div_blockEndA

/-- For `2 ≤ d`, `upperMinkowskiDim (falconerSetB d) = 1`. -/
theorem upperMinkowskiDim_falconerSetB {d : ℕ} (hd : 2 ≤ d) :
    upperMinkowskiDim (falconerSetB d) = 1 :=
  upperMinkowskiDim_baseSet_eq_one_of_subseq hd tendsto_blockEndB_succ_atTop <| by
    simpa using tendsto_compl_freedomCount_div
      (fun k ↦ lt_trans (falconerBlockEnd_strict_lt (k + 1)).1
        (falconerBlockEnd_strict_lt (k + 1)).2.1)
      tendsto_freedomCount_div_blockEndB_succ

/-- For `2 ≤ d`, `dimH (falconerSetB d) = 0`. -/
theorem dimH_falconerSetB {d : ℕ} (hd : 2 ≤ d) : dimH (falconerSetB d) = 0 :=
  dimH_baseSet_eq_zero_of_subseq hd strictMono_falconerBlockEndA.tendsto_atTop <| by
    simpa using tendsto_compl_freedomCount_div (fun k ↦ (falconerBlockEnd_strict_lt k).1)
      tendsto_freedomCount_div_blockEndA

/-- For `2 ≤ d`, `falconerSetB d` does not possess a standard Minkowski dimension. -/
theorem not_exists_hasMinkowskiDim_falconerSetB {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ α : ℝ, HasMinkowskiDim (falconerSetB d) α := fun ⟨_, hα⟩ ↦ by
  linarith [hα.lowerMinkowskiDim_eq.symm.trans (lowerMinkowskiDim_falconerSetB hd),
    hα.upperMinkowskiDim_eq.symm.trans (upperMinkowskiDim_falconerSetB hd)]

/-- For `2 ≤ d`, `euclideanProdSet (falconerSetA d) (falconerSetB d)` has standard Minkowski
dimension `1` despite neither factor admitting a standard Minkowski dimension. -/
theorem hasMinkowskiDim_euclideanProdSet_falconerSet {d : ℕ} (hd : 2 ≤ d) :
    HasMinkowskiDim (euclideanProdSet (falconerSetA d) (falconerSetB d)) 1 :=
  hasMinkowskiDim_euclideanProdSet_baseSet hd falconerIndexSet

/-- For `2 ≤ d`, `dimH (euclideanProdSet (falconerSetA d) (falconerSetB d)) = 1`. -/
theorem dimH_euclideanProdSet_falconerSet {d : ℕ} (hd : 2 ≤ d) :
    dimH (euclideanProdSet (falconerSetA d) (falconerSetB d)) = 1 :=
  dimH_euclideanProdSet_baseSet hd falconerIndexSet

/-- Strict Hausdorff dimension superadditivity `dimH A + dimH B < dimH (A × B)` (`0 < 1`) on
`(falconerSetA d, falconerSetB d)` for every `2 ≤ d`. -/
theorem dimH_falconerSet_add_lt_prod {d : ℕ} (hd : 2 ≤ d) :
    dimH (falconerSetA d) + dimH (falconerSetB d) <
      dimH (euclideanProdSet (falconerSetA d) (falconerSetB d)) := by
  rw [dimH_falconerSetA hd, dimH_falconerSetB hd, dimH_euclideanProdSet_falconerSet hd, add_zero]
  exact zero_lt_one

/-- Real-valued strict Hausdorff dimension superadditivity
`(dimH A).toReal + (dimH B).toReal < (dimH (A × B)).toReal` (`0 < 1`) for `2 ≤ d`. -/
theorem toReal_dimH_falconerSet_add_lt_prod {d : ℕ} (hd : 2 ≤ d) :
    (dimH (falconerSetA d)).toReal + (dimH (falconerSetB d)).toReal <
      (dimH (euclideanProdSet (falconerSetA d) (falconerSetB d))).toReal := by
  rw [dimH_falconerSetA hd, dimH_falconerSetB hd, dimH_euclideanProdSet_falconerSet hd]; norm_num

/-- Strict upper Minkowski dimension subadditivity
`upperMinkowskiDim (A × B) < upperMinkowskiDim A + upperMinkowskiDim B` (`1 < 2`) on
`(falconerSetA d, falconerSetB d)` for every `2 ≤ d`. -/
theorem upperMinkowskiDim_falconerSet_prod_lt_add {d : ℕ} (hd : 2 ≤ d) :
    upperMinkowskiDim (euclideanProdSet (falconerSetA d) (falconerSetB d)) <
      upperMinkowskiDim (falconerSetA d) + upperMinkowskiDim (falconerSetB d) := by
  rw [(hasMinkowskiDim_euclideanProdSet_falconerSet hd).upperMinkowskiDim_eq,
    upperMinkowskiDim_falconerSetA hd, upperMinkowskiDim_falconerSetB hd]; norm_num

/-- Hausdorff dimension (`ℝ≥0∞`-valued) is not product-summable over nonempty bounded Euclidean
subsets. -/
theorem not_isProductSummable_dimH :
    ¬ IsProductSummable (fun _ (X : Set (EuclideanSpace ℝ (Fin _))) ↦ dimH X) := fun hsum ↦
  (dimH_falconerSet_add_lt_prod (le_refl 2)).ne
    (hsum (isBounded_baseSet 2 falconerIndexSet) (isBounded_baseSet 2 falconerIndexSetᶜ)
      (nonempty_baseSet zero_lt_two falconerIndexSet)
      (nonempty_baseSet zero_lt_two falconerIndexSetᶜ))

/-- Real-valued Hausdorff dimension `(dimH ·).toReal` is not product-summable over nonempty bounded
Euclidean subsets. -/
theorem not_isProductSummable_toReal_dimH :
    ¬ IsProductSummable (fun _ (X : Set (EuclideanSpace ℝ (Fin _))) ↦ (dimH X).toReal) :=
  fun hsum ↦ (toReal_dimH_falconerSet_add_lt_prod (le_refl 2)).ne
    (hsum (isBounded_baseSet 2 falconerIndexSet) (isBounded_baseSet 2 falconerIndexSetᶜ)
      (nonempty_baseSet zero_lt_two falconerIndexSet)
      (nonempty_baseSet zero_lt_two falconerIndexSetᶜ))

/-- Upper Minkowski dimension is not product-summable over nonempty bounded Euclidean subsets. -/
theorem not_isProductSummable_upperMinkowskiDim :
    ¬ IsProductSummable (fun _ (X : Set (EuclideanSpace ℝ (Fin _))) ↦ upperMinkowskiDim X) :=
  fun hsum ↦ (upperMinkowskiDim_falconerSet_prod_lt_add (le_refl 2)).ne'
    (hsum (isBounded_baseSet 2 falconerIndexSet) (isBounded_baseSet 2 falconerIndexSetᶜ)
      (nonempty_baseSet zero_lt_two falconerIndexSet)
      (nonempty_baseSet zero_lt_two falconerIndexSetᶜ))

/-- Sequence-independent complementary formula
`nonstdMinkowskiDim Q ε (falconerSetB d) = 1 - nonstdMinkowskiDim Q ε (falconerSetA d)` for every
free ultrafilter `Q`, positive `ε → 0`, and `2 ≤ d`. -/
theorem nonstdMinkowskiDim_falconerSetB_eq_one_sub {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {d : ℕ} (hd : 2 ≤ d) :
    nonstdMinkowskiDim Q ε (falconerSetB d) = 1 - nonstdMinkowskiDim Q ε (falconerSetA d) :=
  nonstdMinkowskiDim_baseSet_compl hQ hε_pos hε_zero hd falconerIndexSet

/-- For every free ultrafilter `Q`, positive `ε → 0`, and `2 ≤ d`,
`nonstdMinkowskiDim Q ε (falconerSetA d) ∈ [0, 1]`. -/
theorem nonstdMinkowskiDim_falconerSetA_mem_Icc {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {d : ℕ} (hd : 2 ≤ d) :
    nonstdMinkowskiDim Q ε (falconerSetA d) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨nonstdMinkowskiDim_nonneg hQ hε_pos hε_zero (isBounded_baseSet d falconerIndexSet),
    (nonstdMinkowskiDim_le_upperMinkowskiDim hQ hε_pos hε_zero
      (isBounded_baseSet d falconerIndexSet)).trans_eq (upperMinkowskiDim_falconerSetA hd)⟩

/-- For every free ultrafilter `Q`, positive `ε → 0`, and `2 ≤ d`,
`nonstdMinkowskiDim Q ε (falconerSetB d) ∈ [0, 1]`. -/
theorem nonstdMinkowskiDim_falconerSetB_mem_Icc {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {d : ℕ} (hd : 2 ≤ d) :
    nonstdMinkowskiDim Q ε (falconerSetB d) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨nonstdMinkowskiDim_nonneg hQ hε_pos hε_zero (isBounded_baseSet d falconerIndexSetᶜ),
    (nonstdMinkowskiDim_le_upperMinkowskiDim hQ hε_pos hε_zero
      (isBounded_baseSet d falconerIndexSetᶜ)).trans_eq (upperMinkowskiDim_falconerSetB hd)⟩

private lemma freedomCount_le_succ (S : Set ℕ) (m : ℕ) :
    freedomCount S m ≤ freedomCount S (m + 1) := by
  classical
  rw [freedomCount_eq_card_filter, freedomCount_eq_card_filter,
    Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp

private lemma abs_freedomRatio_succ_sub_le (S : Set ℕ) {m : ℕ} (hm : 1 ≤ m) :
    |(freedomCount S (m + 1) : ℝ) / ((m : ℝ) + 1) - (freedomCount S m : ℝ) / (m : ℝ)| ≤
      1 / ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hle_succ : (freedomCount S m : ℝ) ≤ freedomCount S (m + 1) := by
    exact_mod_cast freedomCount_le_succ S m
  have hsucc_le : (freedomCount S (m + 1) : ℝ) ≤ freedomCount S m + 1 := by
    exact_mod_cast freedomCount_succ_le S m
  have hle_m : (freedomCount S m : ℝ) ≤ m := by exact_mod_cast freedomCount_le S m
  have hnonneg : (0 : ℝ) ≤ freedomCount S m := Nat.cast_nonneg _
  have heq : 1 / ((m : ℝ) + 1) * (((m : ℝ) + 1) * m) = m := by
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ hm1_pos.ne', one_mul]
  rw [div_sub_div _ _ hm1_pos.ne' hm_pos.ne', abs_div, abs_of_pos (mul_pos hm1_pos hm_pos),
    div_le_iff₀ (mul_pos hm1_pos hm_pos), heq, abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma discrete_ivt {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) {α δ : ℝ} (hδ : 0 ≤ δ)
    (ha : f a ≤ α) (hb : α ≤ f b)
    (hstep : ∀ k, a ≤ k → k < b → |f (k + 1) - f k| ≤ δ) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ |f m - α| ≤ δ := by
  induction b, hab using Nat.le_induction with
  | base =>
    exact ⟨a, le_rfl, le_rfl, by rw [le_antisymm ha hb, sub_self, abs_zero]; exact hδ⟩
  | succ k hak ih =>
    by_cases hfk : α ≤ f k
    · obtain ⟨m, hma, hmk, hm⟩ :=
        ih hfk (fun j hj1 hj2 ↦ hstep j hj1 (Nat.lt_succ_of_lt hj2))
      exact ⟨m, hma, Nat.le_succ_of_le hmk, hm⟩
    · refine ⟨k, hak, Nat.le_succ k, ?_⟩
      have hlt : f k < α := lt_of_not_ge hfk
      have hkd : |f (k + 1) - f k| ≤ δ := hstep k hak (Nat.lt_succ_self k)
      rw [abs_of_neg (sub_neg.mpr hlt)]
      linarith [(abs_le.mp hkd).2]

/-- Every target value `α ∈ [0, 1]` is attained as `nonstdMinkowskiDim Q ε (falconerSetA d)`
simultaneously for all free ultrafilters `Q` by a single positive sequence `ε → 0`. -/
theorem exists_seq_nonstdMinkowskiDim_falconerSetA_eq {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Filter.Tendsto ε Filter.atTop (𝓝 0) ∧
      ∀ {Q : Ultrafilter ℕ}, Q.IsFree → nonstdMinkowskiDim Q ε (falconerSetA d) = α := by
  let q : ℕ → ℝ := fun m ↦ (freedomCount falconerIndexSet m : ℝ) / (m : ℝ)
  let bound : ℕ → ℝ := fun n ↦
    max (max (q (falconerBlockEndB (n + 1))) (1 - q (falconerBlockEndA (n + 2))))
      (1 / ((falconerBlockEndB (n + 1) : ℝ) + 1))
  have hex : ∀ n : ℕ, ∃ m : ℕ, falconerBlockEndB (n + 1) ≤ m ∧ |q m - α| ≤ bound n := by
    intro n
    set a : ℕ := falconerBlockEndB (n + 1)
    set b : ℕ := falconerBlockEndA (n + 2)
    have ha1 : 1 ≤ a :=
      lt_trans (falconerBlockEnd_strict_lt (n + 1)).1 (falconerBlockEnd_strict_lt (n + 1)).2.1
    have hab : a ≤ b := ((falconerBlockEnd_strict_lt 0).2.2 (n + 1)).le
    by_cases hqa : α ≤ q a
    · refine ⟨a, le_rfl, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hqa)]
      have hle : q a - α ≤ q a := by linarith [hα.1]
      exact hle.trans ((le_max_left _ _).trans (le_max_left _ _))
    · by_cases hqb : q b ≤ α
      · refine ⟨b, hab, ?_⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hqb), neg_sub]
        have hle : α - q b ≤ 1 - q b := by linarith [hα.2]
        exact hle.trans ((le_max_right _ _).trans (le_max_left _ _))
      · have hstep : ∀ k, a ≤ k → k < b → |q (k + 1) - q k| ≤ 1 / ((a : ℝ) + 1) := by
          intro k hak _
          have hk1 : 1 ≤ k := ha1.trans hak
          have hdiv_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hak 1)
          dsimp [q]; push_cast
          exact (abs_freedomRatio_succ_sub_le falconerIndexSet hk1).trans hdiv_le
        obtain ⟨m, hma, _, hm_err⟩ := discrete_ivt hab (by positivity)
          (le_of_not_ge hqa) (le_of_not_ge hqb) hstep
        exact ⟨m, hma, hm_err.trans (le_max_right _ _)⟩
  let m : ℕ → ℕ := fun n ↦ (hex n).choose
  have hm_ge : ∀ n, falconerBlockEndB (n + 1) ≤ m n := fun n ↦ (hex n).choose_spec.1
  have hm_err : ∀ n, |q (m n) - α| ≤ bound n := fun n ↦ (hex n).choose_spec.2
  have hm_top : Filter.Tendsto m Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono hm_ge tendsto_blockEndB_succ_atTop
  have hq_tend : Filter.Tendsto (fun n ↦ q (m n)) Filter.atTop (𝓝 α) := by
    have hbound_tend : Filter.Tendsto bound Filter.atTop (𝓝 0) := by
      have hb_tend : Filter.Tendsto (fun n ↦ q (falconerBlockEndB (n + 1)))
          Filter.atTop (𝓝 0) := tendsto_freedomCount_div_blockEndB_succ
      have ha_tend : Filter.Tendsto (fun n ↦ 1 - q (falconerBlockEndA (n + 2)))
          Filter.atTop (𝓝 0) := by
        simpa only [q, Function.comp_apply, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_freedomCount_div_blockEndA.comp (Filter.tendsto_add_atTop_nat 2))
      have hd_tend : Filter.Tendsto (fun n ↦ 1 / ((falconerBlockEndB (n + 1) : ℝ) + 1))
          Filter.atTop (𝓝 0) :=
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp
          tendsto_blockEndB_succ_atTop
      simpa only [max_self] using (hb_tend.max ha_tend).max hd_tend
    have hsub : Filter.Tendsto (fun n ↦ q (m n) - α) Filter.atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_) hbound_tend
      simpa only [Real.norm_eq_abs] using hm_err n
    simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := α))
  let ε : ℕ → ℝ := fun n ↦ ((d : ℝ) ^ (m n))⁻¹
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < d := zero_lt_one.trans hd_gt1
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ inv_pos.mpr (pow_pos hd_pos (m n))
  have hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0) := by
    have hpow_zero : Filter.Tendsto (fun k : ℕ ↦ ((d : ℝ) ^ k)⁻¹) Filter.atTop (𝓝 0) := by
      simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr hd_pos.le) (inv_lt_one_of_one_lt₀ hd_gt1)
    exact hpow_zero.comp hm_top
  refine ⟨ε, hε_pos, hε_zero, fun hQ ↦ ?_⟩
  have hε_gt : Filter.Tendsto ε Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_zero
      (Filter.Eventually.of_forall hε_pos)
  have hdy_sub : Filter.Tendsto
      (fun n ↦ dyadicLogRatio (falconerSetA d) (ε n) - minkowskiLogRatio (falconerSetA d) (ε n))
      Filter.atTop (𝓝 0) :=
    (tendsto_dyadicLogRatio_sub_minkowskiLogRatio (isBounded_baseSet d falconerIndexSet)
      (nonempty_baseSet (by omega) falconerIndexSet)).comp hε_gt
  have hmink_sub : Filter.Tendsto
      (fun n ↦ minkowskiLogRatio (falconerSetA d) (ε n) - q (m n)) Filter.atTop (𝓝 0) := by
    have hC_tend : Filter.Tendsto
        (fun n ↦ (1 + Real.log 3 / Real.log d) / (m n : ℝ)) Filter.atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hm_top
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_) hC_tend
    have hm1 : 1 ≤ m n :=
      (lt_trans (falconerBlockEnd_strict_lt (n + 1)).1
        (falconerBlockEnd_strict_lt (n + 1)).2.1).trans_le (hm_ge n)
    have hlt : ((d : ℝ) ^ (m n + 1))⁻¹ < ε n :=
      inv_strictAnti₀ (pow_pos hd_pos (m n)) (pow_lt_pow_right₀ hd_gt1 (Nat.lt_succ_self (m n)))
    simpa only [Real.norm_eq_abs, falconerSetA_def, q] using
      abs_minkowskiLogRatio_baseSet_sub_le hd falconerIndexSet hm1 hlt le_rfl
  have hdy_tend : Filter.Tendsto (fun n ↦ dyadicLogRatio (falconerSetA d) (ε n))
      Filter.atTop (𝓝 α) := by
    have heq : (fun n ↦ dyadicLogRatio (falconerSetA d) (ε n)) =
        fun n ↦ (dyadicLogRatio (falconerSetA d) (ε n) -
          minkowskiLogRatio (falconerSetA d) (ε n)) +
          (minkowskiLogRatio (falconerSetA d) (ε n) - q (m n)) + q (m n) := by
      ext n; ring
    rw [heq]
    simpa only [add_zero, zero_add] using (hdy_sub.add hmink_sub).add hq_tend
  rw [nonstdMinkowskiDim_def, nonstdFunLimit_def]
  exact hQ.limUnder_eq_of_tendsto_atTop hdy_tend

/-- Sequence-dependence of `nonstdMinkowskiDim` on `falconerSetA d`: for every `2 ≤ d`, there
exist positive sequences `ε₁, ε₂ → 0` giving different nonstandard Minkowski dimensions (for
instance `0` and `1`) along every free ultrafilter `Q`. -/
theorem nonstdMinkowskiDim_falconerSetA_sequence_dependence {d : ℕ} (hd : 2 ≤ d) :
    ∃ ε₁ ε₂ : ℕ → ℝ,
      (∀ n, 0 < ε₁ n) ∧ Filter.Tendsto ε₁ Filter.atTop (𝓝 0) ∧
      (∀ n, 0 < ε₂ n) ∧ Filter.Tendsto ε₂ Filter.atTop (𝓝 0) ∧
      ∀ {Q : Ultrafilter ℕ}, Q.IsFree →
        nonstdMinkowskiDim Q ε₁ (falconerSetA d) ≠ nonstdMinkowskiDim Q ε₂ (falconerSetA d) := by
  obtain ⟨ε₁, hε₁_pos, hε₁_zero, hε₁_eq⟩ :=
    exists_seq_nonstdMinkowskiDim_falconerSetA_eq hd (α := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨ε₂, hε₂_pos, hε₂_zero, hε₂_eq⟩ :=
    exists_seq_nonstdMinkowskiDim_falconerSetA_eq hd (α := 1) ⟨zero_le_one, le_rfl⟩
  refine ⟨ε₁, ε₂, hε₁_pos, hε₁_zero, hε₂_pos, hε₂_zero, fun hQ ↦ ?_⟩
  rw [hε₁_eq hQ, hε₂_eq hQ]
  exact zero_ne_one

end FalconerBlockPartition

end Papers.arxiv_2102_13050

end
