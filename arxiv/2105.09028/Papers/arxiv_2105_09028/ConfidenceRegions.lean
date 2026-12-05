module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Klaassen, "A Note on High-Dimensional Confidence Regions", arXiv:2105.09028 (2021-05-19,
manuscript version August 2020), https://arxiv.org/abs/2105.09028. Original paper copyright (c)
2021 Sven Klaassen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2105_09028.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Confidence Regions, Coverage Guarantees, and Exact Volumes

Definitions and basic geometric and probabilistic properties of the hypercube confidence region
$A_\infty$ and the block-$\ell_p$ confidence region $A_p$ for centered multivariate Gaussian
distributions `multivariateGaussian 0 S` on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2105_09028.hypercubeRadius`, `Papers.arxiv_2105_09028.confidenceHypercube`:
  hypercube radius $c_\alpha^{(\infty)}$ and confidence region $A_\infty$, together with
  nonnegativity (`hypercubeRadius_nonneg`), Gaussian coverage (`coverage_confidenceHypercube`),
  $1$-sparse convexity (`isSparselyConvex_confidenceHypercube`), exact Lebesgue volume
  (`volume_confidenceHypercube`), and strict volume positivity
  (`volume_confidenceHypercube_toReal_pos`).
- `Papers.arxiv_2105_09028.blockLpRadius`,
  `Papers.arxiv_2105_09028.confidenceBlockLpRegion`: block-$\ell_p$ radius $c_\alpha^{(p)}$ and
  confidence region $A_p$, together with nonnegativity (`blockLpRadius_nonneg`), Gaussian coverage
  (`coverage_confidenceBlockLpRegion`), radius comparisons (`hypercubeRadius_le_blockLpRadius`,
  `blockLpRadius_le_rpow_mul_hypercubeRadius`), $s$-sparse convexity
  (`isSparselyConvex_confidenceBlockLpRegion`), exact Lebesgue volume formulas
  (`volume_confidenceBlockLpRegion`, `volume_confidenceBlockLpRegion_pow`), and strict volume
  positivity (`volume_confidenceBlockLpRegion_toReal_pos`).

## Source correspondence

Corresponds to `HDCR/main_section.tex` (lines 1–55 and 119).

## Source notes

The displayed volume equation in `HDCR/main_section.tex`
(line 52) writes $c_\alpha^{(2)}$ in place of $c_\alpha^{(p)}$ and $\Gamma(s/2 + 1)^{1/s}$ in
place of $\Gamma(s/p + 1)^{1/s}$; `Papers.arxiv_2105_09028.volume_confidenceBlockLpRegion` and
`Papers.arxiv_2105_09028.volume_confidenceBlockLpRegion_pow` formalize the repaired formula, and
`Papers.arxiv_2105_09028.ErrataVolumeAndNorms` provides compiling counterexamples (see
`Papers/arxiv_2105_09028/README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_09028

open ProbabilityTheory Matrix Filter Finset Function Real Set
open MeasureTheory (Measure MeasurePreserving volume volume_measurePreserving_piCongrLeft
  volume_measurePreserving_sumPiEquivProdPi volume_preserving_piFinSuccAbove)

/-! ### Hypercube confidence region $A_\infty$ -/

/-- The hypercube radius `c_α^{(∞)} = q_α(‖X‖_∞)` for `X ~ N(0, S)`. -/
@[expose] def hypercubeRadius {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) : ℝ :=
  quantileRV (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S) (fun x ↦ ‖x.ofLp‖) α

/-- Unfolding identity for `hypercubeRadius`. -/
lemma hypercubeRadius_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    hypercubeRadius S α =
      quantileRV (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S) (fun x ↦ ‖x.ofLp‖) α :=
  rfl

/-- The hypercube confidence region `A_∞ = {x ∈ ℝ^d | ‖x‖_∞ ≤ c_α^{(∞)}}`. -/
@[expose] def confidenceHypercube {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ‖x.ofLp‖ ≤ hypercubeRadius S α}

/-- Unfolding identity for `confidenceHypercube`. -/
lemma confidenceHypercube_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    confidenceHypercube S α = {x | ‖x.ofLp‖ ≤ hypercubeRadius S α} :=
  rfl

@[simp]
lemma mem_confidenceHypercube_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ confidenceHypercube S α ↔ ‖x.ofLp‖ ≤ hypercubeRadius S α :=
  Iff.rfl

/-- For `α ∈ (0, 1)`, the hypercube radius `c_α^{(∞)}` is nonnegative. -/
theorem hypercubeRadius_nonneg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : 0 ≤ hypercubeRadius S α := by
  rw [hypercubeRadius_def]
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x.ofLp‖)
      (multivariateGaussian 0 S) :=
    (continuous_norm.comp (PiLp.continuous_ofLp 2 _)).measurable.aemeasurable
  exact quantileRV_nonneg_of_nonneg _ _ hmeas (fun x ↦ norm_nonneg x.ofLp) hα

/-- The hypercube confidence region `A_∞` has Gaussian coverage probability at least `1 - α`
for `α ∈ (0, 1)`. -/
theorem coverage_confidenceHypercube {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) :
    1 - α ≤ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S).real
      (confidenceHypercube S α) := by
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x.ofLp‖)
      (multivariateGaussian 0 S) :=
    (continuous_norm.comp (PiLp.continuous_ofLp 2 _)).measurable.aemeasurable
  rw [confidenceHypercube_def, hypercubeRadius_def]
  exact (quantileRV_le_iff _ _ hmeas hα _).mp le_rfl

/-- For `d > 0`, the confidence hypercube `A_∞` is `1`-sparsely convex. -/
theorem isSparselyConvex_confidenceHypercube {d : ℕ} (hd : 0 < d)
    (S : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    IsSparselyConvex 1 (confidenceHypercube S α) := by
  rw [isSparselyConvex_def]
  let r := hypercubeRadius S α
  let F : Fin d → Set (EuclideanSpace ℝ (Fin d)) := fun q ↦ {x | |x q| ≤ r}
  refine ⟨d, hd, F, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_confidenceHypercube_iff, Set.mem_iInter, F, Set.mem_ofPred_eq]
    constructor
    · intro hx q
      have hq : |x.ofLp q| ≤ ‖x.ofLp‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.ofLp q
      exact hq.trans hx
    · intro hx
      have hr : 0 ≤ r := (abs_nonneg (x ⟨0, hd⟩)).trans (hx ⟨0, hd⟩)
      rw [pi_norm_le_iff_of_nonneg hr]
      intro q
      simpa only [Real.norm_eq_abs] using hx q
  · intro q x hx y hy a b ha hb hab
    simp only [F, Set.mem_ofPred_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x q + b * y q|
        ≤ |a * x q| + |b * y q| := abs_add_le _ _
      _ = a * |x q| + b * |y q| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  · intro q
    refine ⟨{q}, by simp, fun x y hxy ↦ ?_⟩
    have hxq : x q = y q := hxy q (Finset.mem_singleton_self q)
    simp only [F, Set.mem_ofPred_eq, hxq]

/-- Exact Lebesgue volume of the hypercube confidence region `A_∞`:
`V(A_∞) = (2 * c_α^{(∞)}) ^ d`. -/
theorem volume_confidenceHypercube {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    volume (confidenceHypercube S α) = ENNReal.ofReal ((2 * hypercubeRadius S α) ^ d) := by
  have hr : 0 ≤ hypercubeRadius S α := hypercubeRadius_nonneg S hα
  have hpre : confidenceHypercube S α =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Metric.closedBall (0 : Fin d → ℝ) (hypercubeRadius S α) := by
    ext x
    simp [mem_confidenceHypercube_iff, Metric.mem_closedBall, dist_zero_right]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_closedBall.nullMeasurableSet,
    Real.volume_pi_closedBall (0 : Fin d → ℝ) hr, Fintype.card_fin]

/-- When `hypercubeRadius S α > 0`, the Lebesgue volume of `A_∞` has strictly positive real
value. -/
theorem volume_confidenceHypercube_toReal_pos {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hpos : 0 < hypercubeRadius S α) :
    0 < (volume (confidenceHypercube S α)).toReal := by
  rw [volume_confidenceHypercube S hα, ENNReal.toReal_ofReal (by positivity)]
  positivity

/-! ### Block-$\ell_p$ confidence region $A_p$ -/

/-- The block-$\ell_p$ radius `c_α^{(p)} = q_α(\max_k ‖X_{J_k}‖_p)` for `X ~ N(0, S)`. -/
@[expose] def blockLpRadius (s l : ℕ) (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) (p α : ℝ) : ℝ :=
  quantileRV (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S)
    (blockMaxLpNorm s l p) α

/-- Unfolding identity for `blockLpRadius`. -/
lemma blockLpRadius_def (s l : ℕ) (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) (p α : ℝ) :
    blockLpRadius s l S p α =
      quantileRV (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S)
        (blockMaxLpNorm s l p) α :=
  rfl

/-- The block-$\ell_p$ confidence region `A_p = {x ∈ ℝ^{sl} | \max_k ‖x_{J_k}‖_p ≤ c_α^{(p)}}`. -/
@[expose] def confidenceBlockLpRegion (s l : ℕ) (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) (p α : ℝ)
  :
    Set (EuclideanSpace ℝ (Fin (s * l))) :=
  {x | blockMaxLpNorm s l p x ≤ blockLpRadius s l S p α}

/-- Unfolding identity for `confidenceBlockLpRegion`. -/
lemma confidenceBlockLpRegion_def (s l : ℕ) (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ)
    (p α : ℝ) :
    confidenceBlockLpRegion s l S p α = {x | blockMaxLpNorm s l p x ≤ blockLpRadius s l S p α} :=
  rfl

@[simp]
lemma mem_confidenceBlockLpRegion_iff {s l : ℕ} {S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ}
    {p α : ℝ} {x : EuclideanSpace ℝ (Fin (s * l))} :
    x ∈ confidenceBlockLpRegion s l S p α ↔ blockMaxLpNorm s l p x ≤ blockLpRadius s l S p α :=
  Iff.rfl

/-- For `α ∈ (0, 1)`, the block-$\ell_p$ radius `c_α^{(p)}` is nonnegative. -/
theorem blockLpRadius_nonneg (s l : ℕ) (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ)
    (p : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : 0 ≤ blockLpRadius s l S p α := by
  rw [blockLpRadius_def]
  exact quantileRV_nonneg_of_nonneg _ _ (measurable_blockMaxLpNorm s l p).aemeasurable
    (blockMaxLpNorm_nonneg s l p) hα

/-- The block-$\ell_p$ confidence region `A_p` has Gaussian coverage probability at least `1 - α`
for `α ∈ (0, 1)`. -/
theorem coverage_confidenceBlockLpRegion {s l : ℕ} (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ)
    (p : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    1 - α ≤ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S).real
      (confidenceBlockLpRegion s l S p α) := by
  have hmeas : AEMeasurable (blockMaxLpNorm s l p) (multivariateGaussian 0 S) :=
    (measurable_blockMaxLpNorm s l p).aemeasurable
  rw [confidenceBlockLpRegion_def, blockLpRadius_def]
  exact (quantileRV_le_iff _ _ hmeas hα _).mp le_rfl

/-- Comparison `c_α^{(∞)} ≤ c_α^{(p)}` for `0 < s`, `0 < l`, `0 < p`, and `α ∈ (0, 1)`. -/
theorem hypercubeRadius_le_blockLpRadius {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) {p α : ℝ} (hp : 0 < p) (hα : α ∈ Set.Ioo 0 1) :
    hypercubeRadius S α ≤ blockLpRadius s l S p α := by
  rw [hypercubeRadius_def, blockLpRadius_def]
  have hmeas₁ : AEMeasurable (fun x : EuclideanSpace ℝ (Fin (s * l)) ↦ ‖x.ofLp‖)
      (multivariateGaussian 0 S) :=
    (continuous_norm.comp (PiLp.continuous_ofLp 2 _)).measurable.aemeasurable
  have hmeas₂ : AEMeasurable (blockMaxLpNorm s l p) (multivariateGaussian 0 S) :=
    (measurable_blockMaxLpNorm s l p).aemeasurable
  have hne_sl : (Finset.univ : Finset (Fin (s * l))).Nonempty :=
    ⟨⟨0, Nat.mul_pos hs hl⟩, Finset.mem_univ _⟩
  refine quantileRV_mono_of_le _ hmeas₁ hmeas₂ (fun x ↦ ?_) hα
  have hnorm_le : ‖x.ofLp‖ ≤
      Finset.univ.sup' hne_sl (fun i : Fin (s * l) ↦ |x.ofLp i|) := by
    refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i ↦ ?_
    · exact (abs_nonneg _).trans
        (Finset.le_sup' (fun i ↦ |x.ofLp i|) (Finset.mem_univ ⟨0, Nat.mul_pos hs hl⟩))
    · rw [Real.norm_eq_abs]
      exact Finset.le_sup' (fun j : Fin (s * l) ↦ |x.ofLp j|) (Finset.mem_univ i)
  refine hnorm_le.trans (Finset.sup'_le hne_sl _ fun i _ ↦ ?_)
  rw [blockMaxLpNorm_eq_sup' hl p x]
  let kj := (blockEquiv s l).symm i
  have hi : x.ofLp i = blockSubvec s l x.ofLp kj.1 kj.2 := by
    rw [blockSubvec_apply, blockIdx_def, Equiv.apply_symm_apply]
  rw [hi]
  exact (abs_apply_le_lpNorm hp (blockSubvec s l x.ofLp kj.1) kj.2).trans
    (Finset.le_sup' (fun k ↦ lpNorm p (blockSubvec s l x.ofLp k)) (Finset.mem_univ kj.1))

/-- Upper comparison `c_α^{(p)} ≤ s ^ (1 / p) * c_α^{(∞)}` for `0 < s`, `0 < l`, `1 ≤ p`,
and `α ∈ (0, 1)`. -/
theorem blockLpRadius_le_rpow_mul_hypercubeRadius {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) {p α : ℝ} (hp : 1 ≤ p) (hα : α ∈ Set.Ioo 0 1) :
    blockLpRadius s l S p α ≤ (s : ℝ) ^ (1 / p) * hypercubeRadius S α := by
  have hc_pos : 0 < (s : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs) (1 / p)
  have hmeas_norm : AEMeasurable (fun x : EuclideanSpace ℝ (Fin (s * l)) ↦ ‖x.ofLp‖)
      (multivariateGaussian 0 S) :=
    (continuous_norm.comp (PiLp.continuous_ofLp 2 _)).measurable.aemeasurable
  have hmeas_blk : AEMeasurable (blockMaxLpNorm s l p) (multivariateGaussian 0 S) :=
    (measurable_blockMaxLpNorm s l p).aemeasurable
  have hmeas_mul : AEMeasurable (fun x : EuclideanSpace ℝ (Fin (s * l)) ↦
      (s : ℝ) ^ (1 / p) * ‖x.ofLp‖) (multivariateGaussian 0 S) :=
    hmeas_norm.const_mul _
  have hpt : ∀ x : EuclideanSpace ℝ (Fin (s * l)),
      blockMaxLpNorm s l p x ≤ (s : ℝ) ^ (1 / p) * ‖x.ofLp‖ := fun x ↦ by
    rw [blockMaxLpNorm_eq_sup' hl p x]
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hcard : (Fintype.card (Fin s) : ℝ) = s := by simp
    refine (lpNorm_le_card_rpow_mul_sup hp (blockSubvec s l x.ofLp k)).trans ?_
    rw [hcard]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x.ofLp)).mpr fun j ↦ ?_
    exact norm_le_pi_norm x.ofLp (blockIdx s l k j)
  rw [blockLpRadius_def, hypercubeRadius_def]
  calc quantileRV (multivariateGaussian 0 S) (blockMaxLpNorm s l p) α
      ≤ quantileRV (multivariateGaussian 0 S) (fun x ↦ (s : ℝ) ^ (1 / p) * ‖x.ofLp‖) α :=
        quantileRV_mono_of_le _ hmeas_blk hmeas_mul hpt hα
    _ = (s : ℝ) ^ (1 / p) * quantileRV (multivariateGaussian 0 S) (fun x ↦ ‖x.ofLp‖) α :=
        quantileRV_const_mul_of_pos _ _ hmeas_norm hc_pos hα

/-- For `l > 0` and `1 ≤ p`, the block-$\ell_p$ confidence region `A_p` is `s`-sparsely convex. -/
theorem isSparselyConvex_confidenceBlockLpRegion {s l : ℕ} (hl : 0 < l)
    (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) {p : ℝ} (hp : 1 ≤ p) (α : ℝ) :
    IsSparselyConvex s (confidenceBlockLpRegion s l S p α) := by
  rw [isSparselyConvex_def]
  let r := blockLpRadius s l S p α
  let F : Fin l → Set (EuclideanSpace ℝ (Fin (s * l))) :=
    fun k ↦ {x | lpNorm p (blockSubvec s l x.ofLp k) ≤ r}
  refine ⟨l, hl, F, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_confidenceBlockLpRegion_iff, Set.mem_iInter, F, Set.mem_ofPred_eq]
    exact blockMaxLpNorm_le_iff hl
  · intro k x hx y hy a b ha hb hab
    simp only [F, Set.mem_ofPred_eq] at hx hy ⊢
    have hsub : blockSubvec s l (a • x + b • y).ofLp k =
        a • blockSubvec s l x.ofLp k + b • blockSubvec s l y.ofLp k := by
      ext j
      simp
    rw [hsub]
    calc lpNorm p (a • blockSubvec s l x.ofLp k + b • blockSubvec s l y.ofLp k)
        ≤ lpNorm p (a • blockSubvec s l x.ofLp k) + lpNorm p (b • blockSubvec s l y.ofLp k) :=
          lpNorm_add_le hp _ _
      _ = |a| * lpNorm p (blockSubvec s l x.ofLp k) +
            |b| * lpNorm p (blockSubvec s l y.ofLp k) := by
          rw [lpNorm_smul hp, lpNorm_smul hp]
      _ = a * lpNorm p (blockSubvec s l x.ofLp k) +
            b * lpNorm p (blockSubvec s l y.ofLp k) := by
          rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  · intro k
    refine ⟨Finset.univ.image (blockIdx s l k), ?_, fun x y hxy ↦ ?_⟩
    · exact Finset.card_image_le.trans (by simp)
    · have hsub : blockSubvec s l x.ofLp k = blockSubvec s l y.ofLp k := by
        ext j
        exact hxy (blockIdx s l k j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      simp only [F, Set.mem_ofPred_eq, hsub]

private lemma volume_measurePreserving_curry (l s : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin l) (Fin s) ℝ)
      (volume : Measure (Fin l × Fin s → ℝ)) (volume : Measure (Fin l → Fin s → ℝ)) := by
  induction l with
  | zero =>
    refine ⟨(MeasurableEquiv.curry (Fin 0) (Fin s) ℝ).measurable, ?_⟩
    rw [Measure.volume_pi_eq_dirac (ι := Fin 0 × Fin s) isEmptyElim,
      Measure.volume_pi_eq_dirac (ι := Fin 0) isEmptyElim,
      Measure.map_dirac' (MeasurableEquiv.curry (Fin 0) (Fin s) ℝ).measurable]
    congr 1
    exact Subsingleton.elim _ _
  | succ l ih =>
    let eIdx : Fin s ⊕ (Fin l × Fin s) ≃ Fin (l + 1) × Fin s :=
      { toFun := Sum.elim (fun j ↦ (0, j)) (fun p ↦ (p.1.succ, p.2))
        invFun := fun p ↦ Fin.cases (fun _ ↦ Sum.inl p.2) (fun k _ ↦ Sum.inr (k, p.2)) p.1 ()
        left_inv := fun x ↦ by rcases x with j | ⟨k, j⟩ <;> rfl
        right_inv := fun ⟨k, j⟩ ↦ by refine Fin.cases rfl (fun _ ↦ rfl) k }
    have h₁ : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (l + 1) × Fin s ↦ ℝ) eIdx).symm
        volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (l + 1) × Fin s ↦ ℝ) eIdx).symm
    have h₂ : MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin s ⊕ Fin l × Fin s ↦ ℝ)
        volume volume :=
      volume_measurePreserving_sumPiEquivProdPi _
    have h₃ : MeasurePreserving
        (Prod.map id (MeasurableEquiv.curry (Fin l) (Fin s) ℝ))
        (volume : Measure ((Fin s → ℝ) × (Fin l × Fin s → ℝ)))
        (volume : Measure ((Fin s → ℝ) × (Fin l → Fin s → ℝ))) :=
      (MeasurePreserving.id volume).prod ih
    have h₄ : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1) ↦ Fin s → ℝ) 0).symm
        volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (l + 1) ↦ Fin s → ℝ) 0).symm
    have hcomp := h₄.comp (h₃.comp (h₂.comp h₁))
    have heq : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1) ↦ Fin s → ℝ) 0).symm ∘
        Prod.map id ⇑(MeasurableEquiv.curry (Fin l) (Fin s) ℝ) ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin s ⊕ Fin l × Fin s ↦ ℝ) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (l + 1) × Fin s ↦ ℝ) eIdx).symm) =
        ⇑(MeasurableEquiv.curry (Fin (l + 1)) (Fin s) ℝ) := by
      ext g k j
      change (Fin.insertNth (α := fun _ ↦ Fin s → ℝ) 0
        (fun j' ↦ g (0, j')) (fun k' j' ↦ g (k'.succ, j'))) k j = g (k, j)
      refine Fin.cases ?_ (fun k' ↦ ?_) k
      · simp
      · simp
    rwa [heq] at hcomp

/-- Exact Lebesgue volume of the block-$\ell_p$ confidence region `A_p`:
`V(A_p) = ((2 * Γ(1 / p + 1) * c_α^{(p)}) ^ s / Γ(s / p + 1)) ^ l`. -/
theorem volume_confidenceBlockLpRegion {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) {p α : ℝ} (hp : 1 ≤ p) (hα : α ∈ Set.Ioo 0 1) :
    volume (confidenceBlockLpRegion s l S p α) =
      ENNReal.ofReal
        (((2 * Real.Gamma (1 / p + 1) * blockLpRadius s l S p α) ^ s /
            Real.Gamma (s / p + 1)) ^ l) := by
  have hr : 0 ≤ blockLpRadius s l S p α := blockLpRadius_nonneg s l S p hα
  have _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let Φ : EuclideanSpace ℝ (Fin (s * l)) → (Fin l → Fin s → ℝ) :=
    fun x k ↦ blockSubvec s l x.ofLp k
  have hΦ : MeasurePreserving Φ volume volume := by
    have h₁ := PiLp.volume_preserving_ofLp (Fin (s * l))
    have h₂ := (volume_measurePreserving_piCongrLeft
      (fun _ : Fin (s * l) ↦ ℝ) (blockEquiv s l)).symm
    have h₃ := volume_measurePreserving_curry l s
    have hcomp := h₃.comp (h₂.comp h₁)
    have heq : (⇑(MeasurableEquiv.curry (Fin l) (Fin s) ℝ) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (s * l) ↦ ℝ) (blockEquiv s l)).symm ∘
        (@WithLp.ofLp 2 (Fin (s * l) → ℝ))) = Φ := by
      ext x k j
      rfl
    rwa [heq] at hcomp
  let B₀ : Set (Fin s → ℝ) := {y : Fin s → ℝ | lpNorm p y ≤ blockLpRadius s l S p α}
  have hB₀_meas : MeasurableSet B₀ := by
    have hm : Measurable (fun y : Fin s → ℝ ↦ lpNorm p y) := by
      simp only [lpNorm_def]
      refine Measurable.pow_const ?_ (1 / p)
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      exact (continuous_abs.measurable.comp
        (measurable_pi_apply (X := fun _ : Fin s ↦ ℝ) j)).pow_const p
    exact hm measurableSet_Iic
  have hpre : confidenceBlockLpRegion s l S p α = Φ ⁻¹' (Set.univ.pi fun _ : Fin l ↦ B₀) := by
    ext x
    simp only [mem_confidenceBlockLpRegion_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, B₀, Set.mem_ofPred_eq, Φ]
    exact blockMaxLpNorm_le_iff hl
  rw [hpre, hΦ.measure_preimage (MeasurableSet.univ_pi fun _ ↦ hB₀_meas).nullMeasurableSet,
    MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hB₀_vol : volume B₀ =
      ENNReal.ofReal ((2 * Real.Gamma (1 / p + 1) * blockLpRadius s l S p α) ^ s /
        Real.Gamma (s / p + 1)) := by
    have hB₀_eq : B₀ =
        {y : Fin s → ℝ | (∑ i : Fin s, |y i| ^ p) ^ (1 / p) ≤ blockLpRadius s l S p α} := by
      ext y
      simp only [B₀, Set.mem_ofPred_eq, lpNorm_def]
    rw [hB₀_eq]
    have hvol := MeasureTheory.volume_sum_rpow_le (Fin s) hp (blockLpRadius s l S p α)
    simp only [Fintype.card_fin] at hvol
    rw [hvol]
    have hγ₁ : 0 < Real.Gamma (1 / p + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hγ₂ : 0 < Real.Gamma (s / p + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hnonneg : 0 ≤ (2 * Real.Gamma (1 / p + 1)) ^ s / Real.Gamma (s / p + 1) := by positivity
    rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr s)]
    congr 1
    rw [mul_div_assoc', mul_comm (blockLpRadius s l S p α ^ s), ← mul_pow]
  rw [hB₀_vol, ENNReal.ofReal_pow (by positivity)]

/-- Power-$s \cdot l$ form of the volume of `A_p`:
`V(A_p) = (2 * Γ(1 / p + 1) * c_α^{(p)} / Γ(s / p + 1) ^ (1 / s)) ^ (s * l)`. -/
theorem volume_confidenceBlockLpRegion_pow {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) {p α : ℝ} (hp : 1 ≤ p) (hα : α ∈ Set.Ioo 0 1) :
    volume (confidenceBlockLpRegion s l S p α) =
      ENNReal.ofReal
        ((2 * Real.Gamma (1 / p + 1) * blockLpRadius s l S p α /
            Real.Gamma (s / p + 1) ^ (1 / (s : ℝ))) ^ (s * l)) := by
  rw [volume_confidenceBlockLpRegion hs hl S hp hα]
  congr 1
  have hγ₂ : 0 < Real.Gamma (s / p + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hrpow : (Real.Gamma (s / p + 1) ^ (1 / (s : ℝ))) ^ s = Real.Gamma (s / p + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ₂.le, one_div_mul_cancel hs_ne, Real.rpow_one]
  nth_rw 1 [← hrpow]
  rw [← div_pow, ← pow_mul]

/-- When `blockLpRadius s l S p α > 0`, the Lebesgue volume of `A_p` has strictly positive real
value. -/
theorem volume_confidenceBlockLpRegion_toReal_pos {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) {p α : ℝ} (hp : 1 ≤ p)
    (hα : α ∈ Set.Ioo 0 1) (hpos : 0 < blockLpRadius s l S p α) :
    0 < (volume (confidenceBlockLpRegion s l S p α)).toReal := by
  rw [volume_confidenceBlockLpRegion hs hl S hp hα]
  have hγ₁ : 0 < Real.Gamma (1 / p + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hγ₂ : 0 < Real.Gamma (s / p + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hvol_pos :
      0 < ((2 * Real.Gamma (1 / p + 1) * blockLpRadius s l S p α) ^ s /
        Real.Gamma (s / p + 1)) ^ l := by
    positivity
  rw [ENNReal.toReal_ofReal hvol_pos.le]
  exact hvol_pos

end Papers.arxiv_2105_09028
