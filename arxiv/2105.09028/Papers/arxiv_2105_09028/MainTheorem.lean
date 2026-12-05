module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Klaassen, "A Note on High-Dimensional Confidence Regions", arXiv:2105.09028 (2021-05-19,
manuscript version August 2020), https://arxiv.org/abs/2105.09028. Original paper copyright (c)
2021 Sven Klaassen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_09028.BlockConcentration
public import Papers.arxiv_2105_09028.SimulationLimits

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Exponential Volume Decay of High-Dimensional Block-$\ell_p$ Confidence Regions

This module proves the main theorem of Sven Klaassen's *A Note on High-Dimensional Confidence
Regions* (`arXiv:2105.09028`, Theorem 1) together with its intended-domain instantiations on the
Toeplitz AR(1) correlation matrices from the simulation section:

1. **Strict volume positivity & exact volume ratio**: `volume_confidenceRegions_toReal_pos` shows
   that both `A_p` and `A_∞` have strictly positive finite Lebesgue volume for every `l : ℕ`
   (including `l = 0` and `0 < l`), and `volume_ratio_eq_pow` expresses `V(A_p) / V(A_∞)` as the
   `(s * l)`-th power of the Gamma-weighted quantile ratio.
2. **Two-regime proof of exponential volume decay**:
   - For bounded exponents `2 ≤ p ≤ P₀(c, C)`, uniform Stirling decay from
     `tendsto_gamma_ratio_uniform` combined with `blockLpRadius_le_general` yields a uniform
     threshold `s₀(c, C)`.
   - For large exponents `P₀(c, C) ≤ p` and any `s ≥ 2`, bucketing the block maximum variances into
     `M` subintervals of `[c, C]` and pairing `measureReal_lpNorm_blockSubvec_ge_le_sharp` with
     `hypercubeRadius_ge_of_subset` on large buckets beats `κ_p` via
     `gamma_div_gamma_rpow_le_exp_neg`.
3. **Main theorems, AR(1) instantiations, and intended-domain non-vacuity**:
   `volume_ratio_exponential_decay`, `tendsto_volume_ratio_zero`, `main_theorem`,
   `ar1CorrMatrix_main_theorem`, `ar1CorrMatrix_zero_main_theorem`,
   `ar1CorrMatrix_half_main_theorem`, `ar1CorrMatrix_nine_tenths_main_theorem`, and
   `main_theorem_nonvacuous`.

## Main declarations

- `Papers.arxiv_2105_09028.volume_confidenceRegions_toReal_pos`,
  `Papers.arxiv_2105_09028.volume_ratio_eq_pow`: strict positivity and exact power ratio for
  `V(A_p)` and `V(A_∞)`.
- `Papers.arxiv_2105_09028.volume_ratio_exponential_decay`,
  `Papers.arxiv_2105_09028.tendsto_volume_ratio_zero`,
  `Papers.arxiv_2105_09028.main_theorem`: exponential decay and convergence to zero of
  `V(A_p) / V(A_∞)` with uniform sparsity threshold `s₀(c, C)`.
- `Papers.arxiv_2105_09028.ar1CorrMatrix_main_theorem`,
  `Papers.arxiv_2105_09028.ar1CorrMatrix_zero_main_theorem`,
  `Papers.arxiv_2105_09028.ar1CorrMatrix_half_main_theorem`,
  `Papers.arxiv_2105_09028.ar1CorrMatrix_nine_tenths_main_theorem`: instantiations on AR(1)
  correlation matrices (`c_ar ∈ [0, 1)`, `c_ar = 0`, `c_ar = 1 / 2`, `c_ar = 9 / 10`).
- `Papers.arxiv_2105_09028.main_theorem_nonvacuous`: unconditional intended-domain joint witness
  theorem on `ar1CorrMatrix (s * l) (1 / 2)`.

## Source correspondence

- `HDCR/main_section.tex` (``, lines 56–128):
  `Papers.arxiv_2105_09028.volume_confidenceRegions_toReal_pos`,
  `Papers.arxiv_2105_09028.volume_ratio_eq_pow`,
  `Papers.arxiv_2105_09028.volume_ratio_exponential_decay`,
  `Papers.arxiv_2105_09028.tendsto_volume_ratio_zero`,
  `Papers.arxiv_2105_09028.main_theorem`,
  `Papers.arxiv_2105_09028.main_theorem_nonvacuous`.
- `HDCR/simulation.tex`:
  `Papers.arxiv_2105_09028.ar1CorrMatrix_main_theorem`,
  `Papers.arxiv_2105_09028.ar1CorrMatrix_zero_main_theorem`,
  `Papers.arxiv_2105_09028.ar1CorrMatrix_half_main_theorem`,
  `Papers.arxiv_2105_09028.ar1CorrMatrix_nine_tenths_main_theorem`.

## Source notes

While the theorem statement in `HDCR/main_section.tex`
(``, lines 56–62) holds as stated, several intermediate proof-step
inequalities for $p > 2$ (lines 79, 80, 83, 91–93, 110, 114) fail on canonical Gaussian and
positive-definite matrix carriers (see `Papers.arxiv_2105_09028.ErrataVolumeAndNorms`,
`Papers.arxiv_2105_09028.ErrataMatrixAndQuantile`, and `Papers/arxiv_2105_09028/README.md`).
This module establishes the theorem via a repaired two-regime proof.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_09028

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Strict volume positivity and exact volume ratio -/

/-- For every positive block size `s > 0`, block count `l : ℕ` (including `l = 0`), Hermitian
covariance matrix `S` with eigenvalues in `[c, C]` (`0 < c`), exponent `p ≥ 1`, and level
`α ∈ (0, 1)`, both `A_p` and `A_∞` have strictly positive finite Lebesgue volume. -/
theorem volume_confidenceRegions_toReal_pos {s l : ℕ} (hs : 0 < s)
    {S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ} (hS : S.IsHermitian) {c C : ℝ}
    (hc : 0 < c) (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C)
    {p α : ℝ} (hp : 1 ≤ p) (hα : α ∈ Set.Ioo 0 1) :
    0 < (volume (confidenceBlockLpRegion s l S p α)).toReal ∧
      0 < (volume (confidenceHypercube S α)).toReal := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hemp : IsEmpty (Fin (s * 0)) := ⟨fun i ↦ Fin.elim0 (Fin.cast (Nat.mul_zero s) i)⟩
    have huniv_vol : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin (s * 0))))).toReal = 1 := by
      have hpre : (Set.univ : Set (EuclideanSpace ℝ (Fin (s * 0)))) =
          (@WithLp.ofLp 2 (Fin (s * 0) → ℝ)) ⁻¹' Set.univ := rfl
      rw [hpre, (PiLp.volume_preserving_ofLp (Fin (s * 0))).measure_preimage
        MeasurableSet.univ.nullMeasurableSet,
        Measure.volume_pi_eq_dirac (ι := Fin (s * 0)) isEmptyElim, measure_univ,
        ENNReal.toReal_one]
    have hblk_univ : confidenceBlockLpRegion s 0 S p α = Set.univ := by
      ext x
      simp only [mem_confidenceBlockLpRegion_iff, Set.mem_univ, iff_true, blockMaxLpNorm_def,
        dite_eq_right (Nat.not_lt_zero 0)]
      exact blockLpRadius_nonneg s 0 S p hα
    have hhy_univ : confidenceHypercube S α = Set.univ := by
      ext x
      simp only [mem_confidenceHypercube_iff, Set.mem_univ, iff_true]
      have hnorm0 : ‖x.ofLp‖ ≤ 0 := (pi_norm_le_iff_of_nonneg le_rfl).mpr fun i ↦ isEmptyElim i
      exact hnorm0.trans (hypercubeRadius_nonneg S hα)
    rw [hblk_univ, hhy_univ, huniv_vol]
    exact ⟨zero_lt_one, zero_lt_one⟩
  · have hS_psd : S.PosSemidef :=
      hS.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ hc.le.trans (heig i).1
    let i₀ : Fin (s * l) := ⟨0, Nat.mul_pos hs hl⟩
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    let e : EuclideanSpace ℝ (Fin (s * l)) := EuclideanSpace.single i₀ 1
    let w : EuclideanSpace ℝ (Fin (s * l)) := A e
    have hA_sym : A.adjoint = A := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
        show star (CFC.sqrt S) = CFC.sqrt S from
          (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
    have hA_sq (y : EuclideanSpace ℝ (Fin (s * l))) : A (A y) = S.toEuclideanLin y := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        CFC.sqrt_mul_sqrt_self S hS_psd.nonneg, Matrix.toEuclideanCLM_apply]
    have hw_norm_sq : ‖w‖ ^ 2 = S i₀ i₀ := by
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪A e, A e⟫
          = ⟪e, A.adjoint (A e)⟫ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪e, S.toEuclideanLin e⟫ := by rw [hA_sym, hA_sq]
        _ = S i₀ i₀ := by
            simp [e, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply, Matrix.mulVec_single]
    have hcoord (z : EuclideanSpace ℝ (Fin (s * l))) : (A z).ofLp i₀ = ⟪w, z⟫ := by
      have he : (A z).ofLp i₀ = ⟪e, A z⟫ := by simp [e, EuclideanSpace.inner_single_left]
      rw [he, ← ContinuousLinearMap.adjoint_inner_left, hA_sym]
    let v_nn : ℝ≥0 := ⟨‖w‖ ^ 2, sq_nonneg _⟩
    have hv_ne : v_nn ≠ 0 := by
      rw [← NNReal.coe_ne_zero]
      change ‖w‖ ^ 2 ≠ 0
      rw [hw_norm_sq]
      exact (hc.trans_le (diag_mem_Icc_of_eigenvalues_mem_Icc hS heig i₀).1).ne'
    have hmap_w : (stdGaussian (EuclideanSpace ℝ (Fin (s * l)))).map (fun z ↦ ⟪w, z⟫) =
        gaussianReal 0 v_nn := by
      have hmean : (stdGaussian (EuclideanSpace ℝ (Fin (s * l))))[innerSL ℝ w] = 0 :=
        integral_strongDual_stdGaussian (innerSL ℝ w)
      have hvar : Var[innerSL ℝ w; stdGaussian (EuclideanSpace ℝ (Fin (s * l)))] = ‖w‖ ^ 2 := by
        rw [variance_dual_stdGaussian]
        simp
      have hmap := IsGaussian.map_eq_gaussianReal
        (μ := stdGaussian (EuclideanSpace ℝ (Fin (s * l)))) (innerSL ℝ w)
      change (stdGaussian (EuclideanSpace ℝ (Fin (s * l)))).map (fun z ↦ ⟪w, z⟫) = _ at hmap
      rw [hmean, hvar] at hmap
      rw [hmap]
      congr 2
      exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
    have hzero_atom :
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S).real
          {x | ‖x.ofLp‖ ≤ 0} = 0 := by
      have hsub : {x : EuclideanSpace ℝ (Fin (s * l)) | ‖x.ofLp‖ ≤ 0} ⊆
          {x : EuclideanSpace ℝ (Fin (s * l)) | x.ofLp i₀ = 0} := fun x hx ↦ by
        rw [Set.mem_ofPred_eq] at hx ⊢
        have hi : |x.ofLp i₀| ≤ ‖x.ofLp‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.ofLp i₀
        exact abs_nonpos_iff.mp (hi.trans hx)
      have hcoord_zero :
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) S).real
            {x | x.ofLp i₀ = 0} = 0 := by
        rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
          map_measureReal_apply A.continuous.measurable
            (measurableSet_eq_fun (PiLp.continuous_apply 2 _ i₀).measurable measurable_const)]
        have hpre : A ⁻¹' {x : EuclideanSpace ℝ (Fin (s * l)) | x.ofLp i₀ = 0} =
            {z : EuclideanSpace ℝ (Fin (s * l)) | ⟪w, z⟫ = 0} := by
          ext z
          simp [hcoord]
        rw [hpre]
        have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (s * l)) ↦ ⟪w, z⟫) :=
          continuous_const.inner continuous_id
        calc (stdGaussian (EuclideanSpace ℝ (Fin (s * l)))).real {z | ⟪w, z⟫ = 0}
            = ((stdGaussian (EuclideanSpace ℝ (Fin (s * l)))).map
                (fun z ↦ ⟪w, z⟫)).real ({0} : Set ℝ) := by
              rw [map_measureReal_apply hcont.measurable (measurableSet_singleton 0)]; rfl
          _ = (gaussianReal 0 v_nn).real ({0} : Set ℝ) := by rw [hmap_w]
          _ = 0 := by
              rw [Measure.real, gaussianReal_apply 0 hv_ne {0},
                setLIntegral_measure_zero _ _ (measure_singleton 0), ENNReal.toReal_zero]
      exact le_antisymm ((measureReal_mono hsub).trans_eq hcoord_zero) measureReal_nonneg
    have hmeas_norm : AEMeasurable (fun x : EuclideanSpace ℝ (Fin (s * l)) ↦ ‖x.ofLp‖)
        (multivariateGaussian 0 S) :=
      (continuous_norm.comp (PiLp.continuous_ofLp 2 _)).measurable.aemeasurable
    have hhy_pos : 0 < hypercubeRadius S α := by
      rw [hypercubeRadius_def, lt_quantileRV_iff _ _ hmeas_norm hα 0, hzero_atom]
      exact sub_pos.mpr hα.2
    have hblk_pos : 0 < blockLpRadius s l S p α :=
      hhy_pos.trans_le (hypercubeRadius_le_blockLpRadius hs hl S (by linarith) hα)
    exact ⟨volume_confidenceBlockLpRegion_toReal_pos hs hl S hp hα hblk_pos,
      volume_confidenceHypercube_toReal_pos S hα hhy_pos⟩

/-- Exact ratio of the Lebesgue volumes of the block-$\ell_p$ and hypercube confidence regions
for `0 < s`, `0 < l`, `1 ≤ p`, `α ∈ (0, 1)`, and `0 < hypercubeRadius S α`:
`V(A_p) / V(A_∞) = (Γ(1 / p + 1) * c_α^{(p)} / (Γ(s / p + 1) ^ (1 / s) * c_α^{(∞)})) ^ (s * l)`. -/
theorem volume_ratio_eq_pow {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) {p α : ℝ} (hp : 1 ≤ p)
    (hα : α ∈ Set.Ioo 0 1) (hhy_pos : 0 < hypercubeRadius S α) :
    (volume (confidenceBlockLpRegion s l S p α)).toReal /
        (volume (confidenceHypercube S α)).toReal =
      (Real.Gamma (1 / p + 1) * blockLpRadius s l S p α /
        (Real.Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ)) * hypercubeRadius S α)) ^ (s * l) := by
  rw [volume_confidenceBlockLpRegion_pow hs hl S hp hα, volume_confidenceHypercube S hα]
  have hblk_nn : 0 ≤ blockLpRadius s l S p α := blockLpRadius_nonneg s l S p hα
  have hγ₁ : 0 < Real.Gamma (1 / p + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hγ₂ : 0 < Real.Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ)) :=
    Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ← div_pow]
  congr 1
  field_simp [hγ₂.ne', hhy_pos.ne']

/-! ### 2. Two-regime exponential decay proof -/

private lemma volume_ratio_le_pow {s l : ℕ} (hs : 0 < s) (hl : 0 < l)
    (S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) {p α r : ℝ} (hp : 1 ≤ p)
    (hα : α ∈ Set.Ioo 0 1) (hhy_pos : 0 < hypercubeRadius S α)
    (hle : (Real.Gamma (1 / p + 1) / Real.Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ))) *
        (blockLpRadius s l S p α / hypercubeRadius S α) ≤ r) :
    (volume (confidenceBlockLpRegion s l S p α)).toReal /
        (volume (confidenceHypercube S α)).toReal ≤
      r ^ (s * l) := by
  rw [volume_ratio_eq_pow hs hl S hp hα hhy_pos]
  have hblk_nn : 0 ≤ blockLpRadius s l S p α := blockLpRadius_nonneg s l S p hα
  have hγ₁ : 0 < Real.Gamma (1 / p + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hγ₂ : 0 < Real.Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ)) :=
    Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _
  have hrew : Real.Gamma (1 / p + 1) * blockLpRadius s l S p α /
      (Real.Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ)) * hypercubeRadius S α) =
      (Real.Gamma (1 / p + 1) / Real.Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ))) *
        (blockLpRadius s l S p α / hypercubeRadius S α) := by
    field_simp [hγ₂.ne', hhy_pos.ne']
  rw [hrew]
  exact pow_le_pow_left₀ (by positivity) hle (s * l)

private lemma exists_exponent_cutoff {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) :
    ∃ P₀ : ℝ, 2 ≤ P₀ ∧ ∀ {p : ℝ}, P₀ ≤ p →
      (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p) *
          Real.exp (-1 / (6 * p ^ 2)) ≤
        Real.exp (-1 / (12 * p ^ 2)) := by
  have hC_pos : 0 < C := hc.trans_le hcC
  let q : ℝ := 1 - c / (2 * C)
  have hq_ge : 1 / 2 ≤ q := by
    have hle : c / (2 * C) ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) two_pos).mpr (by linarith)
    dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q]; linarith [div_pos hc (mul_pos two_pos hC_pos)]
  have hq_pos : 0 < q := by linarith
  let δ : ℝ := (1 - q) / q
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hq_lt) hq_pos
  have hq_inv : 1 / q = 1 + δ := by dsimp [δ]; field_simp [hq_pos.ne']; ring
  have hbin : ∀ n : ℕ, 1 + (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        cases n with
        | zero => norm_num
        | succ m => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h1 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 + δ)
      have hpoly : 1 + ((n + 1 : ℕ) : ℝ) * δ +
          (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) * δ ^ 2 ≤
          (1 + δ) * (1 + (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2) := by
        push_cast
        nlinarith [mul_nonneg hn_nn (pow_nonneg hδ_pos.le 3),
          show ((1 + δ) * (1 + (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2)) -
            (1 + ((n : ℝ) + 1) * δ + (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) / 2) * δ ^ 2) =
            ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 3 by ring]
      simpa only [pow_succ'] using hpoly.trans h1
  let P₀ : ℝ := max 12 (288 * (C / c) / δ ^ 2)
  refine ⟨P₀, (by norm_num : (2 : ℝ) ≤ 12).trans (le_max_left _ _), fun {p} hp ↦ ?_⟩
  have hp12 : 12 ≤ p := (le_max_left _ _).trans hp
  have hp_pos : 0 < p := by linarith
  have hp_bound : 288 * (C / c) / δ ^ 2 ≤ p := (le_max_right _ _).trans hp
  let n : ℕ := Nat.floor ((p - 2) / 2)
  have hlt_n := Nat.lt_floor_add_one ((p - 2) / 2)
  have hn_ge : (n : ℝ) ≥ p / 3 := by linarith
  have hn1_ge : (n : ℝ) - 1 ≥ p / 4 := by linarith
  have hq_rpow_le : q ^ ((p - 2) / 2) ≤ 24 / (p ^ 2 * δ ^ 2) := by
    have h1 : q ^ ((p - 2) / 2) ≤ q ^ n := by
      simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt.le (Nat.floor_le (by linarith))
    have hinv_eq : (1 + δ) ^ n = (q ^ n)⁻¹ := by rw [← hq_inv, one_div, inv_pow]
    have hquad_lb : p ^ 2 * δ ^ 2 / 24 ≤ (q ^ n)⁻¹ := by
      rw [← hinv_eq]
      have hprod : p ^ 2 * δ ^ 2 / 24 ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 := by
        have hnn : p ^ 2 / 12 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
        nlinarith [sq_nonneg δ]
      linarith [hbin n, show (0 : ℝ) ≤ 1 + (n : ℝ) * δ by positivity]
    have hpos_q : 0 < q ^ n := pow_pos hq_pos n
    have hmul : p ^ 2 * δ ^ 2 / 24 * q ^ n ≤ 1 :=
      (mul_le_mul_of_nonneg_right hquad_lb hpos_q.le).trans_eq (inv_mul_cancel₀ hpos_q.ne')
    exact h1.trans ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hbase_le : 1 + (C / c) * q ^ ((p - 2) / 2) ≤ Real.exp (1 / (12 * p)) := by
    have h1 : (C / c) * (24 / (p ^ 2 * δ ^ 2)) = (288 * (C / c) / δ ^ 2) / (12 * p * p) := by
      field_simp [hc.ne', hδ_pos.ne', hp_pos.ne']; ring
    have hmul : (C / c) * q ^ ((p - 2) / 2) ≤ 1 / (12 * p) :=
      (mul_le_mul_of_nonneg_left hq_rpow_le (by positivity)).trans (h1 ▸
        (div_le_div_of_nonneg_right hp_bound (by positivity)).trans_eq (by field_simp [hp_pos.ne']))
    linarith [Real.add_one_le_exp (1 / (12 * p))]
  have hrpow_le : (1 + (C / c) * q ^ ((p - 2) / 2)) ^ (1 / p) ≤ Real.exp (1 / (12 * p ^ 2)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hbase_le (one_div_nonneg.mpr hp_pos.le)
    rwa [← Real.exp_mul, show 1 / (12 * p) * (1 / p) = 1 / (12 * p ^ 2) by ring] at h1
  calc (1 + (C / c) * q ^ ((p - 2) / 2)) ^ (1 / p) * Real.exp (-1 / (6 * p ^ 2))
      ≤ Real.exp (1 / (12 * p ^ 2)) * Real.exp (-1 / (6 * p ^ 2)) :=
        mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le
    _ = Real.exp (-1 / (12 * p ^ 2)) := by rw [← Real.exp_add]; congr 1; ring

private lemma volume_ratio_decay_caseA {c C P₀ : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hP₀ : 2 ≤ P₀) :
    ∃ s₀ : ℕ, 2 ≤ s₀ ∧ ∀ {p : ℝ}, p ∈ Set.Icc 2 P₀ → ∀ {s : ℕ}, s₀ ≤ s →
      ∀ {α : ℝ}, α ∈ Set.Ioo 0 (1 / 2) →
      ∀ (S : (l : ℕ) → Matrix (Fin (s * l)) (Fin (s * l)) ℝ),
      (hS : ∀ l, (S l).IsHermitian) → (heig : ∀ l i, (hS l).eigenvalues i ∈ Set.Icc c C) →
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, ∀ l ≥ L₀,
        (volume (confidenceBlockLpRegion s l (S l) p α)).toReal /
          (volume (confidenceHypercube (S l) α)).toReal ≤ r ^ (s * l) := by
  have hC_pos : 0 < C := hc.trans_le hcC
  let M : ℝ := 2 * Real.sqrt (C / c)
  have hM : 0 < M := by positivity
  obtain ⟨s₀, hs₀, hgamma⟩ := tendsto_gamma_ratio_uniform hP₀ hM
  refine ⟨s₀, hs₀, fun {p} hp {s} hs {α} hα S hS heig ↦ ?_⟩
  have hs_pos : 0 < s := by omega
  have hp_pos : 0 < p := by linarith [hp.1]
  have hα01 : α ∈ Set.Ioo 0 1 := ⟨hα.1, hα.2.trans (by norm_num)⟩
  let r : ℝ := (Real.Gamma (1 / p + 1) / Real.Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ))) * M
  have hr_pos : 0 < r := mul_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _)) hM
  obtain ⟨M₀, hM₀2, hhy⟩ :=
    hypercubeRadius_ge_univ (C := C) hc (show (1 / 4 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
  have hlog_tend : Tendsto (fun l : ℕ ↦ Real.log ((s * l : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun l ↦ Nat.le_mul_of_pos_left l hs_pos) tendsto_id))
  have h_ev : ∀ᶠ l : ℕ in atTop,
      1 ≤ l ∧ M₀ ≤ s * l ∧ 8 * (s : ℝ) ≤ Real.log ((s * l : ℕ) : ℝ) ∧
        Real.log (1 / α) ≤ (9 / 16 : ℝ) * Real.log ((s * l : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop M₀,
      hlog_tend.eventually_ge_atTop (8 * (s : ℝ)),
      hlog_tend.eventually_ge_atTop ((16 / 9 : ℝ) * Real.log (1 / α))] with l hl1 hMl hls hlα
    exact ⟨hl1, hMl.trans (Nat.le_mul_of_pos_left l hs_pos), hls, by linarith⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp h_ev
  refine ⟨r, ⟨hr_pos, hgamma s hs p hp⟩, L₀, fun l hl ↦ ?_⟩
  obtain ⟨hl1, hMl, hls, hlα⟩ := hL₀ l hl
  obtain ⟨hhy_lb, hhy_pos⟩ := hhy (hS l) (heig l) hα hMl
  have hblk_ub := blockLpRadius_le_general hs_pos hl1 (hS l) hc hcC (heig l) hp.1 hα01
  have hpart1 : Real.sqrt ((s : ℝ) * C) ≤
      (1 / 4 : ℝ) * Real.sqrt (2 * C * Real.log ((s * l : ℕ) : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hpart2 : Real.sqrt (2 * C * Real.log ((l : ℝ) / α)) ≤
      (5 / 4 : ℝ) * Real.sqrt (2 * C * Real.log ((s * l : ℕ) : ℝ)) := by
    have hlog_l := Real.log_le_log (Nat.cast_pos.mpr hl1)
      (by exact_mod_cast Nat.le_mul_of_pos_left l hs_pos : (l : ℝ) ≤ ((s * l : ℕ) : ℝ))
    have hlog_div : Real.log ((l : ℝ) / α) ≤ (25 / 16 : ℝ) * Real.log ((s * l : ℕ) : ℝ) := by
      rw [show (l : ℝ) / α = (l : ℝ) * (1 / α) by ring,
        Real.log_mul (Nat.cast_pos.mpr hl1).ne' (one_div_pos.mpr hα.1).ne']
      linarith
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hratio_le : blockLpRadius s l (S l) p α / hypercubeRadius (S l) α ≤ M := by
    rw [div_le_iff₀ hhy_pos]
    have hC_eq : Real.sqrt (2 * C * Real.log ((s * l : ℕ) : ℝ)) =
        Real.sqrt (C / c) * Real.sqrt (2 * c * Real.log ((s * l : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hc.ne']
    have h1 : (3 / 2 : ℝ) * Real.sqrt (2 * C * Real.log ((s * l : ℕ) : ℝ)) =
        M * ((1 - (1 / 4 : ℝ)) * Real.sqrt (2 * c * Real.log ((s * l : ℕ) : ℝ))) := by
      rw [hC_eq]; dsimp [M]; ring
    exact (by linarith : blockLpRadius s l (S l) p α ≤ _).trans
      (h1.symm ▸ mul_le_mul_of_nonneg_left hhy_lb hM.le)
  have hgam_nn : 0 ≤ Real.Gamma (1 / p + 1) / Real.Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ)) :=
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _).le
  exact volume_ratio_le_pow hs_pos hl1 (S l) (by linarith [hp.1]) hα01 hhy_pos
    (mul_le_mul_of_nonneg_left hratio_le hgam_nn)

private lemma exists_bucket_partition {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) {δ_blk : ℝ}
    (hδ : 0 < δ_blk) :
    ∃ (M : ℕ) (τ : ℕ → ℝ), 0 < M ∧
      (∀ m < M, τ (m + 1) ≤ τ m * (1 + δ_blk)) ∧
      (∀ m ≤ M, τ m ∈ Set.Icc c C) ∧
      (∀ y ∈ Set.Icc c C, ∃ m : Fin M, y ∈ Set.Icc (τ m.1) (τ (m.1 + 1))) := by
  let M : ℕ := Nat.ceil ((C - c) / (c * δ_blk)) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let w : ℝ := (C - c) / (M : ℝ)
  have hw_nn : 0 ≤ w := div_nonneg (sub_nonneg.mpr hcC) (Nat.cast_nonneg M)
  let τ : ℕ → ℝ := fun m ↦ c + (m : ℝ) * w
  refine ⟨M, τ, hM_pos, fun m _ ↦ ?_, fun m hm ↦ ?_, fun y hy ↦ ?_⟩
  · have hceil : (C - c) / (c * δ_blk) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hw_le : w ≤ c * δ_blk := by
      dsimp [w]
      rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
      linarith [(div_le_iff₀ (mul_pos hc hδ)).mp hceil]
    have hcm : c ≤ τ m := by dsimp [τ]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hw_nn]
    dsimp [τ]; push_cast; nlinarith
  · refine ⟨by dsimp [τ]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hw_nn], ?_⟩
    dsimp [τ, w]
    have hle : (m : ℝ) * ((C - c) / (M : ℝ)) ≤ (M : ℝ) * ((C - c) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hw_nn
    have hM_eq : (M : ℝ) * ((C - c) / (M : ℝ)) = C - c := by
      field_simp [(Nat.cast_pos.mpr hM_pos).ne']
    linarith
  · classical
    have hτM : τ M = C := by
      dsimp [τ, w]; field_simp [(Nat.cast_pos.mpr hM_pos).ne']; ring
    have hex : ∃ m : ℕ, m < M ∧ y ≤ τ (m + 1) :=
      ⟨M - 1, Nat.sub_lt hM_pos Nat.one_pos,
        by rw [Nat.sub_add_cancel hM_pos]; exact hy.2.trans_eq hτM.symm⟩
    let m₀ : ℕ := Nat.find hex
    have hm₀_spec := Nat.find_spec hex
    refine ⟨⟨m₀, hm₀_spec.1⟩, ?_, hm₀_spec.2⟩
    rcases Nat.eq_zero_or_pos m₀ with hm0 | hmpos
    · dsimp only; rw [hm0]; simp [τ, hy.1]
    · have hprev : ¬ y ≤ τ ((m₀ - 1) + 1) := fun h ↦
        Nat.find_min hex (Nat.sub_lt hmpos Nat.one_pos) ⟨(Nat.sub_le m₀ 1).trans_lt hm₀_spec.1, h⟩
      rw [Nat.sub_add_cancel hmpos] at hprev
      linarith [not_le.mp hprev]

private lemma one_le_kappa {c C p : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hp : 0 ≤ p) :
    1 ≤ (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p) := by
  have hC_pos : 0 < C := hc.trans_le hcC
  have h1c : 0 ≤ 1 - c / (2 * C) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hterm : 0 ≤ (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2) :=
    mul_nonneg (div_nonneg hC_pos.le hc.le) (Real.rpow_nonneg h1c _)
  exact Real.one_le_rpow (by linarith) (one_div_nonneg.mpr hp)

private lemma caseB_bucket_tail_le {c C p : ℝ} {s l M M₀ : ℕ}
    (hc : 0 < c) (hcC : c ≤ C) (hp2 : 2 ≤ p) (hs_pos : 0 < s) (hl_pos : 0 < l) (hM_pos : 0 < M)
    {α η δ_blk : ℝ} (hα : α ∈ Set.Ioo 0 (1 / 2)) (hη : η ∈ Set.Ioo 0 1) (hδ_pos : 0 < δ_blk)
    (h1δ_exp : 1 + δ_blk ≤ Real.exp (1 / (48 * p ^ 2)))
    {τ : ℕ → ℝ} (hτ_step : ∀ m < M, τ (m + 1) ≤ τ m * (1 + δ_blk))
    (hτ_Icc : ∀ m ≤ M, τ m ∈ Set.Icc c C)
    {S : Matrix (Fin (s * l)) (Fin (s * l)) ℝ} (hS : S.IsHermitian)
    (heig : ∀ i, hS.eigenvalues i ∈ Set.Icc c C)
    (hhy_sub : ∀ (S_idx : Finset (Fin (s * l))), M₀ ≤ S_idx.card →
      ∀ {τ_sq : ℝ}, (∀ j ∈ S_idx, τ_sq ≤ S j j) →
      (1 - η) * Real.sqrt (2 * τ_sq * Real.log (S_idx.card : ℝ)) ≤ hypercubeRadius S α)
    (hhy_univ : (1 - η) * Real.sqrt (2 * c * Real.log ((s * l : ℕ) : ℝ)) ≤ hypercubeRadius S α)
    (hhy_pos : 0 < hypercubeRadius S α) (hlog_dim_pos : 0 < Real.log ((s * l : ℕ) : ℝ))
    (hpowM : (M₀ : ℝ) ≤ ((s * l : ℕ) : ℝ) ^ (c / (4 * C)))
    (hpowα : 2 * (M : ℝ) / α ≤ ((s * l : ℕ) : ℝ) ^ (c / (4 * C)))
    (hlogδ : Real.log (2 * (M : ℝ) / α) ≤ δ_blk * (c / (4 * C)) * Real.log ((s * l : ℕ) : ℝ))
    (diagMax : Fin l → ℝ) (bucketIdx : Fin l → Fin M)
    (hdiagMax_eq : ∀ k : Fin l, ∃ j₀ : Fin s, S (blockIdx s l k j₀) (blockIdx s l k j₀) = diagMax k)
    (hdiag_le_max : ∀ k : Fin l, ∀ j : Fin s, S (blockIdx s l k j) (blockIdx s l k j) ≤ diagMax k)
    (hbucket_spec : ∀ k : Fin l, diagMax k ∈ Set.Icc (τ (bucketIdx k).1) (τ ((bucketIdx k).1 + 1)))
    (m : Fin M) :
    let κ_p := (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p)
    let t := κ_p * (Real.exp (1 / (48 * p ^ 2)) / (1 - η)) * hypercubeRadius S α
    ∑ k ∈ Finset.univ.filter (fun k ↦ bucketIdx k = m), (multivariateGaussian 0 S).real
        {x | Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p (blockSubvec s l x.ofLp k)} ≤
      α / (2 * (M : ℝ)) := by
  classical
  have hC_pos : 0 < C := hc.trans_le hcC
  have hdim_pos : (0 : ℝ) < ((s * l : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hs_pos hl_pos)
  let κ_p : ℝ := (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p)
  have hκ_ge1 : 1 ≤ κ_p := one_le_kappa hc hcC (by linarith)
  let t : ℝ := κ_p * (Real.exp (1 / (48 * p ^ 2)) / (1 - η)) * hypercubeRadius S α
  have ht_nonneg : 0 ≤ t := mul_nonneg (mul_nonneg (zero_le_one.trans hκ_ge1)
    (div_nonneg (Real.exp_pos _).le (sub_pos.mpr hη.2).le)) hhy_pos.le
  let Bm : Finset (Fin l) := Finset.univ.filter fun k ↦ bucketIdx k = m
  change ∑ k ∈ Bm, _ ≤ _
  rcases eq_or_lt_of_le (Nat.zero_le Bm.card) with hm0 | hm_pos
  · rw [Finset.card_eq_zero.mp hm0.symm, Finset.sum_empty]; exact div_nonneg hα.1.le (by positivity)
  have hm_ge1 : (1 : ℝ) ≤ Bm.card := by exact_mod_cast hm_pos
  have hlog_Bm_pos : 0 < Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α) := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
    have h2Mα_gt : 1 < 2 * (M : ℝ) / α := (one_lt_div hα.1).mpr (by linarith [hα.2])
    refine Real.log_pos (h2Mα_gt.trans_le ?_)
    rw [div_le_div_iff_of_pos_right hα.1]; nlinarith [show (0 : ℝ) ≤ 2 * (M : ℝ) by positivity]
  have hτm_pos : 0 < τ m.1 := hc.trans_le (hτ_Icc m.1 m.2.le).1
  have hτmp_pos : 0 < τ (m.1 + 1) := hc.trans_le (hτ_Icc (m.1 + 1) m.2).1
  have hreq : Real.sqrt (2 * τ (m.1 + 1) * Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α)) ≤
      (Real.exp (1 / (48 * p ^ 2)) / (1 - η)) * hypercubeRadius S α := by
    by_cases hsmall : (Bm.card : ℝ) ≤ ((s * l : ℕ) : ℝ) ^ (c / (4 * C))
    · have hlog_ub : Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α) ≤
          2 * (c / (4 * C)) * Real.log ((s * l : ℕ) : ℝ) := by
        have h1 : 2 * (M : ℝ) * (Bm.card : ℝ) / α ≤
            (((s * l : ℕ) : ℝ) ^ (c / (4 * C))) * (((s * l : ℕ) : ℝ) ^ (c / (4 * C))) := by
          rw [show 2 * (M : ℝ) * (Bm.card : ℝ) / α = (2 * (M : ℝ) / α) * (Bm.card : ℝ) by ring]
          exact mul_le_mul hpowα hsmall (Nat.cast_nonneg _) (by positivity)
        have h2 := Real.log_le_log (div_pos (mul_pos (mul_pos two_pos (Nat.cast_pos.mpr hM_pos))
          (Nat.cast_pos.mpr hm_pos)) hα.1) h1
        rw [Real.log_mul (Real.rpow_pos_of_pos hdim_pos _).ne'
          (Real.rpow_pos_of_pos hdim_pos _).ne', Real.log_rpow hdim_pos] at h2
        linarith
      have hrad_le : 2 * τ (m.1 + 1) * Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α) ≤
          2 * c * Real.log ((s * l : ℕ) : ℝ) := by
        have hτ_ub : τ (m.1 + 1) ≤ C := (hτ_Icc (m.1 + 1) m.2).2
        have hlog_Bm_nn : 0 ≤ Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α) := hlog_Bm_pos.le
        have hstep : 2 * τ (m.1 + 1) * Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α) ≤
            2 * C * (2 * (c / (4 * C)) * Real.log ((s * l : ℕ) : ℝ)) := by gcongr
        rw [show 2 * C * (2 * (c / (4 * C)) * Real.log ((s * l : ℕ) : ℝ)) =
          c * Real.log ((s * l : ℕ) : ℝ) by field_simp [hC_pos.ne']; ring] at hstep
        nlinarith [mul_nonneg hc.le hlog_dim_pos.le]
      calc Real.sqrt (2 * τ (m.1 + 1) * Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α))
          ≤ Real.sqrt (2 * c * Real.log ((s * l : ℕ) : ℝ)) := Real.sqrt_le_sqrt hrad_le
        _ ≤ hypercubeRadius S α / (1 - η) :=
            (le_div_iff₀ (sub_pos.mpr hη.2)).mpr (by linarith [hhy_univ])
        _ ≤ Real.exp (1 / (48 * p ^ 2)) * (hypercubeRadius S α / (1 - η)) :=
            le_mul_of_one_le_left (div_nonneg hhy_pos.le (sub_pos.mpr hη.2).le)
              (Real.one_le_exp (by positivity))
        _ = (Real.exp (1 / (48 * p ^ 2)) / (1 - η)) * hypercubeRadius S α := by ring
    · push Not at hsmall
      let pick : Fin l → Fin (s * l) := fun k ↦ blockIdx s l k (hdiagMax_eq k).choose
      have hpick_inj : Function.Injective pick := fun k₁ k₂ h ↦
        (Prod.ext_iff.mp ((blockEquiv s l).injective h)).1
      let S_idx_m : Finset (Fin (s * l)) := Bm.image pick
      have hcard_Sm : S_idx_m.card = Bm.card := Finset.card_image_of_injective Bm hpick_inj
      have hdiag_Sm : ∀ i ∈ S_idx_m, τ m.1 ≤ S i i := fun i hi ↦ by
        rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
        rw [(hdiagMax_eq k).choose_spec]; exact (Finset.mem_filter.mp hk).2 ▸ (hbucket_spec k).1
      have hhy_m :=
        hhy_sub S_idx_m (hcard_Sm.symm ▸ (by exact_mod_cast hpowM.trans hsmall.le)) hdiag_Sm
      rw [hcard_Sm] at hhy_m
      have hτ_le : τ (m.1 + 1) ≤ τ m.1 * Real.exp (1 / (48 * p ^ 2)) :=
        (hτ_step m.1 m.2).trans (mul_le_mul_of_nonneg_left h1δ_exp hτm_pos.le)
      have hlog_Bm_lb :
          (c / (4 * C)) * Real.log ((s * l : ℕ) : ℝ) ≤ Real.log (Bm.card : ℝ) := by
        rw [← Real.log_rpow hdim_pos]
        exact Real.log_le_log (Real.rpow_pos_of_pos hdim_pos _) hsmall.le
      have hlog_le : Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α) ≤
          Real.exp (1 / (48 * p ^ 2)) * Real.log (Bm.card : ℝ) := by
        have h1 : Real.log (2 * (M : ℝ) / α) ≤ δ_blk * Real.log (Bm.card : ℝ) :=
          hlogδ.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog_Bm_lb hδ_pos.le)
        rw [show 2 * (M : ℝ) * (Bm.card : ℝ) / α = (2 * (M : ℝ) / α) * (Bm.card : ℝ) by ring,
          Real.log_mul (div_pos (mul_pos two_pos (Nat.cast_pos.mpr hM_pos)) hα.1).ne'
            (Nat.cast_pos.mpr hm_pos).ne']
        exact (by linarith : Real.log (2 * (M : ℝ) / α) + Real.log (Bm.card : ℝ) ≤
          (1 + δ_blk) * Real.log (Bm.card : ℝ)).trans
          (mul_le_mul_of_nonneg_right h1δ_exp (Real.log_nonneg hm_ge1))
      have hprod_le : 2 * τ (m.1 + 1) * Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α) ≤
          Real.exp (1 / (48 * p ^ 2)) ^ 2 * (2 * τ m.1 * Real.log (Bm.card : ℝ)) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hτ_le zero_le_two) hlog_le hlog_Bm_pos.le
          (by positivity)).trans_eq (by ring)
      calc Real.sqrt (2 * τ (m.1 + 1) * Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α))
          ≤ Real.sqrt (Real.exp (1 / (48 * p ^ 2)) ^ 2 * (2 * τ m.1 * Real.log (Bm.card : ℝ))) :=
            Real.sqrt_le_sqrt hprod_le
        _ = Real.exp (1 / (48 * p ^ 2)) * Real.sqrt (2 * τ m.1 * Real.log (Bm.card : ℝ)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
        _ ≤ Real.exp (1 / (48 * p ^ 2)) * (hypercubeRadius S α / (1 - η)) :=
            mul_le_mul_of_nonneg_left ((le_div_iff₀ (sub_pos.mpr hη.2)).mpr (by linarith [hhy_m]))
              (Real.exp_pos _).le
        _ = (Real.exp (1 / (48 * p ^ 2)) / (1 - η)) * hypercubeRadius S α := by ring
  have ht_sq_ge :
      2 * τ (m.1 + 1) * κ_p ^ 2 * Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α) ≤ t ^ 2 := by
    have hmul :
        κ_p * Real.sqrt (2 * τ (m.1 + 1) * Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α)) ≤ t :=
      (mul_le_mul_of_nonneg_left hreq (zero_le_one.trans hκ_ge1)).trans_eq (by dsimp [t]; ring)
    have hsq := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hκ_ge1) (Real.sqrt_nonneg _)) hmul 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hτmp_pos.le) hlog_Bm_pos.le)]
      at hsq
    linarith
  have hterm_le : ∀ k ∈ Bm, (multivariateGaussian 0 S).real
        {x | Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p (blockSubvec s l x.ofLp k)} ≤
        α / (2 * (M : ℝ) * (Bm.card : ℝ)) := fun k hk ↦ by
    have hk_diag : ∀ j : Fin s, S (blockIdx s l k j) (blockIdx s l k j) ≤ τ (m.1 + 1) :=
      fun j ↦ (hdiag_le_max k j).trans ((Finset.mem_filter.mp hk).2 ▸ (hbucket_spec k).2)
    have hsharp := measureReal_lpNorm_blockSubvec_ge_le_sharp hs_pos hl_pos hS hc hcC
      heig k hk_diag (hτ_Icc (m.1 + 1) m.2).1 hp2 ht_nonneg
    have hdiv : Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α) ≤
        t ^ 2 / (2 * (τ (m.1 + 1) * κ_p ^ 2)) :=
      (le_div_iff₀ (mul_pos two_pos (mul_pos hτmp_pos
        (sq_pos_of_pos (zero_lt_one.trans_le hκ_ge1))))).mpr (by linarith)
    have h1 : Real.exp (-t ^ 2 / (2 * (τ (m.1 + 1) * κ_p ^ 2))) ≤
        Real.exp (-Real.log (2 * (M : ℝ) * (Bm.card : ℝ) / α)) :=
      Real.exp_le_exp.mpr (by rw [show -t ^ 2 / (2 * (τ (m.1 + 1) * κ_p ^ 2)) =
        -(t ^ 2 / (2 * (τ (m.1 + 1) * κ_p ^ 2))) by ring]; linarith)
    rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos (mul_pos two_pos (Nat.cast_pos.mpr hM_pos))
      (Nat.cast_pos.mpr hm_pos)) hα.1), inv_div] at h1
    exact hsharp.trans h1
  calc ∑ k ∈ Bm, (multivariateGaussian 0 S).real
          {x | Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p (blockSubvec s l x.ofLp k)}
      ≤ ∑ _k ∈ Bm, (α / (2 * (M : ℝ) * (Bm.card : ℝ))) := Finset.sum_le_sum hterm_le
    _ = α / (2 * (M : ℝ)) := by
        simp [Finset.sum_const]; field_simp [(Nat.cast_pos.mpr hm_pos).ne']

private lemma caseB_sqrt_sC_le {c C p hy_rad l_log : ℝ} {s : ℕ}
    (hc : 0 < c) (hcC : c ≤ C) (hp2 : 2 ≤ p) (hhy_pos : 0 < hy_rad)
    (hhy_univ : (1 - (1 - Real.exp (-1 / (48 * p ^ 2)))) * Real.sqrt (2 * c * l_log) ≤ hy_rad)
    (hlogs : (s : ℝ) * C ≤ (1 - Real.exp (-1 / (48 * p ^ 2))) ^ 2 * (2 * c * l_log)) :
    Real.sqrt ((s : ℝ) * C) ≤
      (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p) *
        (Real.exp (1 / (16 * p ^ 2)) - Real.exp (1 / (24 * p ^ 2))) * hy_rad := by
  let η : ℝ := 1 - Real.exp (-1 / (48 * p ^ 2))
  let κ_p : ℝ := (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p)
  have hη_nn : 0 ≤ η := by
    dsimp [η]
    have hneg : -1 / (48 * p ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    linarith [Real.exp_le_one_iff.mpr hneg]
  have h1 : Real.sqrt ((s : ℝ) * C) ≤ η * Real.sqrt (2 * c * l_log) := by
    rw [← Real.sqrt_sq hη_nn, ← Real.sqrt_mul (sq_nonneg _)]; exact Real.sqrt_le_sqrt hlogs
  have hid : η = (Real.exp (1 / (48 * p ^ 2)) - 1) * (1 - η) := by
    dsimp [η]
    rw [show 1 - (1 - Real.exp (-1 / (48 * p ^ 2))) = Real.exp (-1 / (48 * p ^ 2)) by ring,
      sub_mul, one_mul, ← Real.exp_add, show 1 / (48 * p ^ 2) + -1 / (48 * p ^ 2) = 0 by ring,
      Real.exp_zero]
  have h2 : η * Real.sqrt (2 * c * l_log) ≤ (Real.exp (1 / (48 * p ^ 2)) - 1) * hy_rad := by
    rw [hid, mul_assoc]
    exact mul_le_mul_of_nonneg_left hhy_univ (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  have hfac : Real.exp (1 / (16 * p ^ 2)) - Real.exp (1 / (24 * p ^ 2)) =
      Real.exp (1 / (24 * p ^ 2)) * (Real.exp (1 / (48 * p ^ 2)) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h3 : Real.exp (1 / (48 * p ^ 2)) - 1 ≤
      κ_p * (Real.exp (1 / (16 * p ^ 2)) - Real.exp (1 / (24 * p ^ 2))) := by
    rw [hfac, ← mul_assoc]
    exact le_mul_of_one_le_left (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
      (one_le_mul_of_one_le_of_one_le (one_le_kappa hc hcC (by linarith))
        (Real.one_le_exp (by positivity)))
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hhy_pos.le))

private lemma volume_ratio_decay_caseB {c C P₀ : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hcut : ∀ {p : ℝ}, P₀ ≤ p →
      (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p) *
          Real.exp (-1 / (6 * p ^ 2)) ≤
        Real.exp (-1 / (12 * p ^ 2)))
    {p : ℝ} (hp2 : 2 ≤ p) (hp : P₀ ≤ p) {s : ℕ} (hs : 2 ≤ s)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 (1 / 2))
    (S : (l : ℕ) → Matrix (Fin (s * l)) (Fin (s * l)) ℝ)
    (hS : ∀ l, (S l).IsHermitian) (heig : ∀ l i, (hS l).eigenvalues i ∈ Set.Icc c C) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, ∀ l ≥ L₀,
      (volume (confidenceBlockLpRegion s l (S l) p α)).toReal /
        (volume (confidenceHypercube (S l) α)).toReal ≤ r ^ (s * l) := by
  classical
  have hs_pos : 0 < s := by omega
  have hp_pos : 0 < p := by linarith
  have hα01 : α ∈ Set.Ioo 0 1 := ⟨hα.1, hα.2.trans (by norm_num)⟩
  let δ_blk : ℝ := 1 / (48 * p ^ 2)
  have hδ_pos : 0 < δ_blk := by positivity
  have h1δ_exp : 1 + δ_blk ≤ Real.exp (1 / (48 * p ^ 2)) := by
    linarith [Real.add_one_le_exp (1 / (48 * p ^ 2))]
  obtain ⟨M, τ, hM_pos, hτ_step, hτ_Icc, hbucket_ex⟩ := exists_bucket_partition hc hcC hδ_pos
  let η : ℝ := 1 - Real.exp (-1 / (48 * p ^ 2))
  have hη : η ∈ Set.Ioo 0 1 :=
    ⟨by dsimp [η]; linarith [Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num)
        (by positivity) : -1 / (48 * p ^ 2) < 0)],
      by dsimp [η]; linarith [Real.exp_pos (-1 / (48 * p ^ 2))]⟩
  obtain ⟨M₀, hM₀2, hhy_sub⟩ := hypercubeRadius_ge_of_subset (C := C) hc hη
  let θ_exp : ℝ := c / (4 * C)
  have hC_pos : 0 < C := hc.trans_le hcC
  have hθ_pos : 0 < θ_exp := by positivity
  let κ_p : ℝ := (1 + (C / c) * (1 - c / (2 * C)) ^ ((p - 2) / 2)) ^ (1 / p)
  have hdim_tend : Tendsto (fun l : ℕ ↦ ((s * l : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun l ↦ Nat.le_mul_of_pos_left l hs_pos) tendsto_id)
  have hrpow_tend : Tendsto (fun l : ℕ ↦ ((s * l : ℕ) : ℝ) ^ θ_exp) atTop atTop :=
    (tendsto_rpow_atTop hθ_pos).comp hdim_tend
  have hlog_tend : Tendsto (fun l : ℕ ↦ Real.log ((s * l : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hdim_tend
  have h_ev : ∀ᶠ l : ℕ in atTop,
      1 ≤ l ∧ M₀ ≤ s * l ∧ (M₀ : ℝ) ≤ ((s * l : ℕ) : ℝ) ^ θ_exp ∧
      2 * (M : ℝ) / α ≤ ((s * l : ℕ) : ℝ) ^ θ_exp ∧
      Real.log (2 * (M : ℝ) / α) ≤ δ_blk * θ_exp * Real.log ((s * l : ℕ) : ℝ) ∧
      (s : ℝ) * C ≤ η ^ 2 * (2 * c * Real.log ((s * l : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop M₀,
      hrpow_tend.eventually_ge_atTop (M₀ : ℝ), hrpow_tend.eventually_ge_atTop (2 * (M : ℝ) / α),
      hlog_tend.eventually_ge_atTop (Real.log (2 * (M : ℝ) / α) / (δ_blk * θ_exp)),
      hlog_tend.eventually_ge_atTop (((s : ℝ) * C) / (η ^ 2 * (2 * c)))]
      with l hl1 hMl hpowM hpowα hlogδ hlogs
    refine ⟨hl1, hMl.trans (Nat.le_mul_of_pos_left l hs_pos), hpowM, hpowα,
      (div_le_iff₀' (mul_pos hδ_pos hθ_pos)).mp hlogδ,
      (by rw [← mul_assoc]; exact (div_le_iff₀' (mul_pos (sq_pos_of_pos hη.1)
        (mul_pos two_pos hc))).mp hlogs)⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp h_ev
  let r : ℝ := Real.exp (-1 / (48 * p ^ 2))
  refine ⟨r, ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))⟩, L₀, fun l hl ↦ ?_⟩
  obtain ⟨hl1, hMl, hpowM, hpowα, hlogδ, hlogs⟩ := hL₀ l hl
  have hlog_dim_pos : 0 < Real.log ((s * l : ℕ) : ℝ) :=
    Real.log_pos (by have : 2 ≤ s * l := hM₀2.trans hMl; exact_mod_cast (by omega : 1 < s * l))
  have hhy_univ : (1 - η) * Real.sqrt (2 * c * Real.log ((s * l : ℕ) : ℝ)) ≤
      hypercubeRadius (S l) α := by
    have h1 := hhy_sub (hS l) (heig l) hα Finset.univ (by simpa using hMl)
      (fun j _ ↦ (diag_mem_Icc_of_eigenvalues_mem_Icc (hS l) (heig l) j).1)
    simpa only [Finset.card_univ, Fintype.card_fin] using h1
  have hhy_pos : 0 < hypercubeRadius (S l) α :=
    (mul_pos (sub_pos.mpr hη.2)
      (Real.sqrt_pos.mpr (mul_pos (by positivity) hlog_dim_pos))).trans_le hhy_univ
  let diagMax : Fin l → ℝ := fun k ↦ Finset.univ.sup' ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩
    (fun j : Fin s ↦ S l (blockIdx s l k j) (blockIdx s l k j))
  have hdiagMax_eq : ∀ k : Fin l,
      ∃ j₀ : Fin s, S l (blockIdx s l k j₀) (blockIdx s l k j₀) = diagMax k := fun k ↦ by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩
      (fun j : Fin s ↦ S l (blockIdx s l k j) (blockIdx s l k j))
    exact ⟨j₀, hj₀.symm⟩
  have hdiag_le_max : ∀ k : Fin l, ∀ j : Fin s,
      S l (blockIdx s l k j) (blockIdx s l k j) ≤ diagMax k := fun k j ↦
    Finset.le_sup' (fun i ↦ S l (blockIdx s l k i) (blockIdx s l k i)) (Finset.mem_univ j)
  have hdiagMax_mem : ∀ k : Fin l, diagMax k ∈ Set.Icc c C := fun k ↦ by
    obtain ⟨j₀, hj₀⟩ := hdiagMax_eq k
    rw [← hj₀]; exact diag_mem_Icc_of_eigenvalues_mem_Icc (hS l) (heig l) (blockIdx s l k j₀)
  let bucketIdx : Fin l → Fin M := fun k ↦ (hbucket_ex (diagMax k) (hdiagMax_mem k)).choose
  have hbucket_spec : ∀ k : Fin l,
      diagMax k ∈ Set.Icc (τ (bucketIdx k).1) (τ ((bucketIdx k).1 + 1)) :=
    fun k ↦ (hbucket_ex (diagMax k) (hdiagMax_mem k)).choose_spec
  let B : Fin M → Finset (Fin l) := fun m ↦ Finset.univ.filter fun k ↦ bucketIdx k = m
  let t : ℝ := κ_p * (Real.exp (1 / (48 * p ^ 2)) / (1 - η)) * hypercubeRadius (S l) α
  have hsum_all : ∑ k : Fin l, (multivariateGaussian 0 (S l)).real
        {x | Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p (blockSubvec s l x.ofLp k)} ≤ α := by
    have hpart : (Finset.univ : Finset (Fin l)) = (Finset.univ : Finset (Fin M)).biUnion B := by
      ext k; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
      exact ⟨bucketIdx k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) B := by
      intro m₁ _ m₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro k hk₁ hk₂
      exact hne ((Finset.mem_filter.mp hk₁).2.symm.trans (Finset.mem_filter.mp hk₂).2)
    rw [hpart, Finset.sum_biUnion hdisj]
    calc ∑ m : Fin M, ∑ k ∈ B m, (multivariateGaussian 0 (S l)).real
            {x | Real.sqrt ((s : ℝ) * C) + t ≤ lpNorm p (blockSubvec s l x.ofLp k)}
        ≤ ∑ _m : Fin M, (α / (2 * (M : ℝ))) := Finset.sum_le_sum fun m _ ↦
          caseB_bucket_tail_le hc hcC hp2 hs_pos hl1 hM_pos hα hη hδ_pos h1δ_exp hτ_step
            hτ_Icc (hS l) (heig l)
            (fun S_idx hm' {τ_sq} hτ' ↦ hhy_sub (hS l) (heig l) hα S_idx hm' hτ')
            hhy_univ hhy_pos hlog_dim_pos hpowM hpowα hlogδ diagMax bucketIdx hdiagMax_eq
            hdiag_le_max hbucket_spec m
      _ = α / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [(Nat.cast_pos.mpr hM_pos).ne']
      _ ≤ α := by linarith [hα.1]
  have hblk_le := blockLpRadius_le_of_sum_tail_le hl1 (S l) hα01 hsum_all
  have hsqrt_sC_le := caseB_sqrt_sC_le hc hcC hp2 hhy_pos hhy_univ hlogs
  have ht_eq : t = κ_p * Real.exp (1 / (24 * p ^ 2)) * hypercubeRadius (S l) α := by
    have h1η : 1 - η = Real.exp (-1 / (48 * p ^ 2)) := by dsimp [η]; ring
    dsimp [t]
    rw [h1η, div_eq_mul_inv, ← Real.exp_neg, show -(-1 / (48 * p ^ 2)) = 1 / (48 * p ^ 2) by ring,
      ← Real.exp_add, show 1 / (48 * p ^ 2) + 1 / (48 * p ^ 2) = 1 / (24 * p ^ 2) by ring]
  have hblk_comb : blockLpRadius s l (S l) p α ≤
      κ_p * Real.exp (1 / (16 * p ^ 2)) * hypercubeRadius (S l) α :=
    (hblk_le.trans (add_le_add hsqrt_sC_le ht_eq.le)).trans_eq (by ring)
  have hfinal_mul :
      (Real.Gamma (1 / p + 1) / Real.Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ))) *
          (blockLpRadius s l (S l) p α / hypercubeRadius (S l) α) ≤ r := by
    calc (Real.Gamma (1 / p + 1) / Real.Gamma ((s : ℝ) / p + 1) ^ (1 / (s : ℝ))) *
            (blockLpRadius s l (S l) p α / hypercubeRadius (S l) α)
        ≤ Real.exp (-1 / (6 * p ^ 2)) * (κ_p * Real.exp (1 / (16 * p ^ 2))) :=
          mul_le_mul (gamma_div_gamma_rpow_le_exp_neg hs hp2)
            ((div_le_iff₀ hhy_pos).mpr hblk_comb)
            (div_nonneg (blockLpRadius_nonneg s l (S l) p hα01) hhy_pos.le) (Real.exp_pos _).le
      _ = (κ_p * Real.exp (-1 / (6 * p ^ 2))) * Real.exp (1 / (16 * p ^ 2)) := by ring
      _ ≤ Real.exp (-1 / (12 * p ^ 2)) * Real.exp (1 / (16 * p ^ 2)) :=
          mul_le_mul_of_nonneg_right (hcut hp) (Real.exp_pos _).le
      _ = r := by dsimp [r]; rw [← Real.exp_add]; congr 1; ring
  exact volume_ratio_le_pow hs_pos hl1 (S l) (by linarith) hα01 hhy_pos hfinal_mul

/-! ### 3. Main Theorems (`Theorem 1`) -/

/-- **Exponential volume decay of high-dimensional block-$\ell_p$ confidence regions**: given
uniform spectral bounds `0 < c ≤ C`, there exists a sparsity threshold `s₀ > 0` depending only on
`c` and `C` such that for every `p ≥ 2`, `s ≥ s₀`, `α ∈ (0, 1 / 2)`, and sequence of covariance
matrices `S l` with eigenvalues in `[c, C]`, both regions have strictly positive finite Lebesgue
volume for all `l` and the volume ratio `V(A_p) / V(A_∞)` decays at least exponentially as
`r ^ (s * l)` with `r ∈ (0, 1)`. -/
theorem volume_ratio_exponential_decay {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ {p : ℝ}, 2 ≤ p → ∀ {s : ℕ}, s₀ ≤ s →
      ∀ {α : ℝ}, α ∈ Set.Ioo 0 (1 / 2) →
      ∀ (S : (l : ℕ) → Matrix (Fin (s * l)) (Fin (s * l)) ℝ),
      (hS : ∀ l, (S l).IsHermitian) → (heig : ∀ l i, (hS l).eigenvalues i ∈ Set.Icc c C) →
      (∀ l, 0 < (volume (confidenceBlockLpRegion s l (S l) p α)).toReal ∧
        0 < (volume (confidenceHypercube (S l) α)).toReal) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, ∀ l ≥ L₀,
        (volume (confidenceBlockLpRegion s l (S l) p α)).toReal /
          (volume (confidenceHypercube (S l) α)).toReal ≤ r ^ (s * l) := by
  obtain ⟨P₀, hP₀, hcut⟩ := exists_exponent_cutoff hc hcC
  obtain ⟨s₀, hs₀, hcaseA⟩ := volume_ratio_decay_caseA hc hcC hP₀
  refine ⟨s₀, by omega, fun {p} hp2 {s} hs {α} hα S hS heig ↦ ?_⟩
  have hs_pos : 0 < s := by omega
  have hp1 : 1 ≤ p := by linarith
  have hα01 : α ∈ Set.Ioo 0 1 := ⟨hα.1, hα.2.trans (by norm_num)⟩
  refine ⟨fun l ↦ volume_confidenceRegions_toReal_pos hs_pos (hS l) hc (heig l) hp1 hα01, ?_⟩
  rcases le_or_gt p P₀ with hpA | hpB
  · exact hcaseA ⟨hp2, hpA⟩ hs hα S hS heig
  · exact volume_ratio_decay_caseB hc hcC hcut hp2 hpB.le (hs₀.trans hs) hα S hS heig

/-- **Exponential decay and asymptotic negligibility of block-$\ell_p$ volume ratios**: combines
strict volume positivity, `tendsto_volume_ratio_zero`, and `volume_ratio_exponential_decay` with a
common sparsity threshold `s₀ > 0`. -/
theorem main_theorem {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ {p : ℝ}, 2 ≤ p → ∀ {s : ℕ}, s₀ ≤ s →
      ∀ {α : ℝ}, α ∈ Set.Ioo 0 (1 / 2) →
      ∀ (S : (l : ℕ) → Matrix (Fin (s * l)) (Fin (s * l)) ℝ),
      (hS : ∀ l, (S l).IsHermitian) → (heig : ∀ l i, (hS l).eigenvalues i ∈ Set.Icc c C) →
      (∀ l, 0 < (volume (confidenceBlockLpRegion s l (S l) p α)).toReal ∧
        0 < (volume (confidenceHypercube (S l) α)).toReal) ∧
      Tendsto
          (fun l ↦
            (volume (confidenceBlockLpRegion s l (S l) p α)).toReal /
              (volume (confidenceHypercube (S l) α)).toReal)
          atTop (𝓝 0) ∧
        ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, ∀ l ≥ L₀,
          (volume (confidenceBlockLpRegion s l (S l) p α)).toReal /
            (volume (confidenceHypercube (S l) α)).toReal ≤ r ^ (s * l) := by
  obtain ⟨s₀, hs₀, hdec⟩ := volume_ratio_exponential_decay hc hcC
  refine ⟨s₀, hs₀, fun {p} hp2 {s} hs {α} hα S hS heig ↦ ?_⟩
  obtain ⟨hvol_pos, r, hr, L₀, hle⟩ := hdec hp2 hs hα S hS heig
  have hrs : r ^ s < 1 := pow_lt_one₀ hr.1.le hr.2 (by omega)
  have htend : Tendsto (fun l : ℕ ↦ r ^ (s * l)) atTop (𝓝 0) := by
    simpa only [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hr.1.le s) hrs
  refine ⟨hvol_pos, squeeze_zero' (.of_forall fun l ↦ div_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg) (eventually_atTop.mpr ⟨L₀, hle⟩) htend, r, hr, L₀, hle⟩

/-- **Asymptotic negligibility of block-$\ell_p$ confidence regions**: under the hypotheses of
`volume_ratio_exponential_decay`, both confidence regions have strictly positive finite volume for
all `l` and the volume ratio `V(A_p) / V(A_∞)` converges to `0` as the block count `l → ∞`. -/
theorem tendsto_volume_ratio_zero {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ {p : ℝ}, 2 ≤ p → ∀ {s : ℕ}, s₀ ≤ s →
      ∀ {α : ℝ}, α ∈ Set.Ioo 0 (1 / 2) →
      ∀ (S : (l : ℕ) → Matrix (Fin (s * l)) (Fin (s * l)) ℝ),
      (hS : ∀ l, (S l).IsHermitian) → (heig : ∀ l i, (hS l).eigenvalues i ∈ Set.Icc c C) →
      (∀ l, 0 < (volume (confidenceBlockLpRegion s l (S l) p α)).toReal ∧
        0 < (volume (confidenceHypercube (S l) α)).toReal) ∧
      Tendsto
        (fun l ↦
          (volume (confidenceBlockLpRegion s l (S l) p α)).toReal /
            (volume (confidenceHypercube (S l) α)).toReal)
        atTop (𝓝 0) := by
  obtain ⟨s₀, hs₀, hmain⟩ := main_theorem hc hcC
  refine ⟨s₀, hs₀, fun {p} hp2 {s} hs {α} hα S hS heig ↦ ?_⟩
  obtain ⟨hvol_pos, htend, _⟩ := hmain hp2 hs hα S hS heig
  exact ⟨hvol_pos, htend⟩

/-! ### 4. Intended-domain instantiations and non-vacuity on AR(1) correlation matrices -/

/-- Instantiation of `main_theorem` on the Toeplitz AR(1) correlation matrices
`ar1CorrMatrix (s * l) c_ar` for any `c_ar ∈ [0, 1)`, using the uniform spectral enclosure
`[(1 - c_ar) / (1 + c_ar), (1 + c_ar) / (1 - c_ar)]`. -/
theorem ar1CorrMatrix_main_theorem {c_ar : ℝ} (hc_ar : c_ar ∈ Set.Ico 0 1) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ {p : ℝ}, 2 ≤ p → ∀ {s : ℕ}, s₀ ≤ s →
      ∀ {α : ℝ}, α ∈ Set.Ioo 0 (1 / 2) →
      (∀ l, 0 < (volume (confidenceBlockLpRegion s l (ar1CorrMatrix (s * l) c_ar) p α)).toReal ∧
        0 < (volume (confidenceHypercube (ar1CorrMatrix (s * l) c_ar) α)).toReal) ∧
      Tendsto
          (fun l ↦
            (volume (confidenceBlockLpRegion s l (ar1CorrMatrix (s * l) c_ar) p α)).toReal /
              (volume (confidenceHypercube (ar1CorrMatrix (s * l) c_ar) α)).toReal)
          atTop (𝓝 0) ∧
        ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, ∀ l ≥ L₀,
          (volume (confidenceBlockLpRegion s l (ar1CorrMatrix (s * l) c_ar) p α)).toReal /
            (volume (confidenceHypercube (ar1CorrMatrix (s * l) c_ar) α)).toReal ≤
              r ^ (s * l) := by
  have hc : 0 < (1 - c_ar) / (1 + c_ar) := div_pos (sub_pos.mpr hc_ar.2) (by linarith [hc_ar.1])
  have hcC : (1 - c_ar) / (1 + c_ar) ≤ (1 + c_ar) / (1 - c_ar) := by
    rw [div_le_div_iff₀ (by linarith [hc_ar.1]) (sub_pos.mpr hc_ar.2)]
    nlinarith [hc_ar.1]
  obtain ⟨s₀, hs₀, hmain⟩ := main_theorem hc hcC
  refine ⟨s₀, hs₀, fun {p} hp2 {s} hs {α} hα ↦ hmain hp2 hs hα
    (fun l ↦ ar1CorrMatrix (s * l) c_ar)
    (fun l ↦ isHermitian_ar1CorrMatrix (s * l) c_ar)
    (fun l i ↦ eigenvalues_ar1CorrMatrix_mem_Icc (s * l) hc_ar i)⟩

/-- Simulation specialization of `main_theorem` for the AR(1) parameter `c_ar = 0` (identity
correlation matrix, eigenvalues equal to `1`). -/
theorem ar1CorrMatrix_zero_main_theorem :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ {p : ℝ}, 2 ≤ p → ∀ {s : ℕ}, s₀ ≤ s →
      ∀ {α : ℝ}, α ∈ Set.Ioo 0 (1 / 2) →
      (∀ l, 0 < (volume (confidenceBlockLpRegion s l (ar1CorrMatrix (s * l) 0) p α)).toReal ∧
        0 < (volume (confidenceHypercube (ar1CorrMatrix (s * l) 0) α)).toReal) ∧
      Tendsto
          (fun l ↦
            (volume (confidenceBlockLpRegion s l (ar1CorrMatrix (s * l) 0) p α)).toReal /
              (volume (confidenceHypercube (ar1CorrMatrix (s * l) 0) α)).toReal)
          atTop (𝓝 0) ∧
        ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, ∀ l ≥ L₀,
          (volume (confidenceBlockLpRegion s l (ar1CorrMatrix (s * l) 0) p α)).toReal /
            (volume (confidenceHypercube (ar1CorrMatrix (s * l) 0) α)).toReal ≤
              r ^ (s * l) := by
  obtain ⟨s₀, hs₀, hmain⟩ := main_theorem (c := (1 : ℝ)) (C := 1) zero_lt_one le_rfl
  exact ⟨s₀, hs₀, fun {p} hp2 {s} hs {α} hα ↦ hmain hp2 hs hα
    (fun l ↦ ar1CorrMatrix (s * l) 0)
    (fun l ↦ isHermitian_ar1CorrMatrix (s * l) 0)
    (fun l i ↦ by rw [eigenvalues_ar1CorrMatrix_zero (s * l) i]; exact ⟨le_rfl, le_rfl⟩)⟩

/-- Simulation specialization of `main_theorem` for the AR(1) parameter `c_ar = 1 / 2` (eigenvalues
in `[1 / 3, 3]`). -/
theorem ar1CorrMatrix_half_main_theorem :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ {p : ℝ}, 2 ≤ p → ∀ {s : ℕ}, s₀ ≤ s →
      ∀ {α : ℝ}, α ∈ Set.Ioo 0 (1 / 2) →
      (∀ l, 0 < (volume (confidenceBlockLpRegion s l
        (ar1CorrMatrix (s * l) (1 / 2)) p α)).toReal ∧
        0 < (volume (confidenceHypercube (ar1CorrMatrix (s * l) (1 / 2)) α)).toReal) ∧
      Tendsto (fun l ↦ (volume (confidenceBlockLpRegion s l
        (ar1CorrMatrix (s * l) (1 / 2)) p α)).toReal /
        (volume (confidenceHypercube (ar1CorrMatrix (s * l) (1 / 2)) α)).toReal)
        atTop (𝓝 0) ∧
        ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, ∀ l ≥ L₀,
          (volume (confidenceBlockLpRegion s l
            (ar1CorrMatrix (s * l) (1 / 2)) p α)).toReal /
            (volume (confidenceHypercube (ar1CorrMatrix (s * l) (1 / 2)) α)).toReal ≤
              r ^ (s * l) := by
  obtain ⟨s₀, hs₀, hmain⟩ := main_theorem (c := (1 / 3 : ℝ)) (C := 3) (by norm_num) (by norm_num)
  exact ⟨s₀, hs₀, fun {p} hp2 {s} hs {α} hα ↦ hmain hp2 hs hα
    (fun l ↦ ar1CorrMatrix (s * l) (1 / 2))
    (fun l ↦ isHermitian_ar1CorrMatrix (s * l) (1 / 2))
    (fun l i ↦ eigenvalues_ar1CorrMatrix_half (s * l) i)⟩

/-- Simulation specialization of `main_theorem` for the AR(1) parameter `c_ar = 9 / 10`
(eigenvalues in `[1 / 19, 19]`). -/
theorem ar1CorrMatrix_nine_tenths_main_theorem :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ {p : ℝ}, 2 ≤ p → ∀ {s : ℕ}, s₀ ≤ s →
      ∀ {α : ℝ}, α ∈ Set.Ioo 0 (1 / 2) →
      (∀ l, 0 < (volume (confidenceBlockLpRegion s l
        (ar1CorrMatrix (s * l) (9 / 10)) p α)).toReal ∧
        0 < (volume (confidenceHypercube (ar1CorrMatrix (s * l) (9 / 10)) α)).toReal) ∧
      Tendsto (fun l ↦ (volume (confidenceBlockLpRegion s l
        (ar1CorrMatrix (s * l) (9 / 10)) p α)).toReal /
        (volume (confidenceHypercube (ar1CorrMatrix (s * l) (9 / 10)) α)).toReal)
        atTop (𝓝 0) ∧
        ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, ∀ l ≥ L₀,
          (volume (confidenceBlockLpRegion s l
            (ar1CorrMatrix (s * l) (9 / 10)) p α)).toReal /
            (volume (confidenceHypercube (ar1CorrMatrix (s * l) (9 / 10)) α)).toReal ≤
              r ^ (s * l) := by
  obtain ⟨s₀, hs₀, hmain⟩ := main_theorem (c := (1 / 19 : ℝ)) (C := 19) (by norm_num) (by norm_num)
  exact ⟨s₀, hs₀, fun {p} hp2 {s} hs {α} hα ↦ hmain hp2 hs hα
    (fun l ↦ ar1CorrMatrix (s * l) (9 / 10))
    (fun l ↦ isHermitian_ar1CorrMatrix (s * l) (9 / 10))
    (fun l i ↦ eigenvalues_ar1CorrMatrix_nine_tenths (s * l) i)⟩

/-- Unconditional intended-domain joint witness theorem for `main_theorem`: on the non-diagonal
AR(1) correlation family `S l = ar1CorrMatrix (s * l) (1 / 2)` with uniform spectral enclosure
`[1 / 3, 3]`, there exist concrete block size `s ≥ 2`, exponent `p = 3 > 2`, and level
`α = 1 / 4 ∈ (0, 1 / 2)` satisfying all hypotheses of `main_theorem` together with non-identity
(`S l ≠ 1` for `1 ≤ l`), Gaussian coverage (`1 - α ≤ P(X ∈ A_∞)` and `1 - α ≤ P(X ∈ A_p)`),
sparse convexity (`IsSparselyConvex 1 A_∞` and `IsSparselyConvex s A_p`), strict positivity of
both region volumes for all `l`, convergence `V(A_p) / V(A_∞) → 0`, and exponential decay
`V(A_p) / V(A_∞) ≤ r ^ (s * l)`. -/
theorem main_theorem_nonvacuous :
    ∃ (c C : ℝ) (s : ℕ) (p α : ℝ)
      (S : (l : ℕ) → Matrix (Fin (s * l)) (Fin (s * l)) ℝ)
      (hS : ∀ l, (S l).IsHermitian),
      0 < c ∧ c < C ∧ 2 ≤ s ∧ 2 < p ∧ α ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      (∀ l i, (hS l).eigenvalues i ∈ Set.Icc c C) ∧
      (∀ l, 1 ≤ l → S l ≠ 1) ∧
      (∀ l,
        1 - α ≤ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) (S l)).real
          (confidenceHypercube (S l) α) ∧
        1 - α ≤ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) (S l)).real
          (confidenceBlockLpRegion s l (S l) p α)) ∧
      (∀ l, 1 ≤ l →
        IsSparselyConvex 1 (confidenceHypercube (S l) α) ∧
        IsSparselyConvex s (confidenceBlockLpRegion s l (S l) p α)) ∧
      (∀ l,
        0 < (volume (confidenceBlockLpRegion s l (S l) p α)).toReal ∧
        0 < (volume (confidenceHypercube (S l) α)).toReal) ∧
      Tendsto
        (fun l ↦
          (volume (confidenceBlockLpRegion s l (S l) p α)).toReal /
            (volume (confidenceHypercube (S l) α)).toReal)
        atTop (𝓝 0) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ L₀ : ℕ, ∀ l ≥ L₀,
        (volume (confidenceBlockLpRegion s l (S l) p α)).toReal /
          (volume (confidenceHypercube (S l) α)).toReal ≤ r ^ (s * l) := by
  obtain ⟨s₀, _, hmain⟩ := main_theorem (c := (1 / 3 : ℝ)) (C := 3) (by norm_num) (by norm_num)
  let s : ℕ := max s₀ 2
  have hs2 : 2 ≤ s := le_max_right s₀ 2
  have hs0 : s₀ ≤ s := le_max_left s₀ 2
  let S : (l : ℕ) → Matrix (Fin (s * l)) (Fin (s * l)) ℝ :=
    fun l ↦ ar1CorrMatrix (s * l) (1 / 2)
  let hS : ∀ l, (S l).IsHermitian := fun l ↦ isHermitian_ar1CorrMatrix (s * l) (1 / 2)
  have heig : ∀ l i, (hS l).eigenvalues i ∈ Set.Icc (1 / 3 : ℝ) 3 :=
    fun l i ↦ eigenvalues_ar1CorrMatrix_half (s * l) i
  have hα : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2) := by constructor <;> norm_num
  have hα01 : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨hvol_pos, htend, r, hr, L₀, hdec⟩ :=
    hmain (p := 3) (by norm_num) hs0 hα S hS heig
  refine ⟨1 / 3, 3, s, 3, 1 / 4, S, hS, by norm_num, by norm_num, hs2, by norm_num, hα,
    heig, fun l hl h1 ↦ ?_, fun l ↦ ?_, fun l hl ↦ ?_, hvol_pos, htend, r, hr, L₀, hdec⟩
  · have hdim : 2 ≤ s * l := by nlinarith
    let i₀ : Fin (s * l) := ⟨0, by omega⟩
    let i₁ : Fin (s * l) := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [i₀, i₁] at hv
      omega
    have hent := congrFun (congrFun h1 i₀) i₁
    simp only [S, ar1CorrMatrix_apply, Matrix.one_apply_ne hne, i₀, i₁] at hent
    norm_num at hent
  · exact ⟨coverage_confidenceHypercube (S l) hα01,
      coverage_confidenceBlockLpRegion (S l) 3 hα01⟩
  · exact ⟨isSparselyConvex_confidenceHypercube (Nat.mul_pos (by omega) hl) (S l) (1 / 4),
      isSparselyConvex_confidenceBlockLpRegion hl (S l) (by norm_num) (1 / 4)⟩

end Papers.arxiv_2105_09028

end
