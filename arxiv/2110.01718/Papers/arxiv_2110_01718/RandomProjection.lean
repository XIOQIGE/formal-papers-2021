module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudam Surasinghe, Erik M. Bollt,
   "Randomized Projection Learning Method for Dynamic Mode Decomposition", arXiv:2110.01718 (v1),
   https://arxiv.org/abs/2110.01718, DOI: https://doi.org/10.3390/math9212803. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.GaussianOSE
public import PaperLib.Probability.Concentration.JohnsonLindenstrauss

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Johnson–Lindenstrauss Random Projection and Rank Preservation

Formalization of the random-projection theory used in randomized dynamic mode decomposition
(`arXiv:2110.01718v1`, Section 2.3 and Section 3.2):

1. **Johnson–Lindenstrauss dimension-reduction lemma (`jl_lemma_linearMap`)**: existence of a
   linear map preserving pairwise squared Euclidean distances of `M` points in `ℝ^N` up to
   `1 ± ε` when `24 * log M / ε^2 ≤ L`.
2. **Distributional Gaussian projection tail bounds (`random_projection_unit_vector_exp`,
   `random_projection_unit_vector`, `random_projection_unit_vector_combined`)**: two-sided
   exponential deviation probability for a fixed unit vector under the scaled Gaussian matrix
   measure `Matrix.scaledGaussianMatrixMeasure L N`, including both the `≤ δ` and prefactor-free
   `≤ exp (-C₂ * L * ε^2)` forms for `L ≥ C₁ * log (1 / δ) / ε^2`.
3. **Almost-sure kernel and rank preservation (`ae_disjoint_ker_gaussianProjection`,
   `ae_ker_gaussianScaledMatrix_mul_eq`, `ae_rank_gaussianScaledMatrix_mul_eq`,
   `measureReal_ker_gaussianScaledMatrix_mul_eq_one`)**: for any subspace `W` of dimension at most
   `L`, a Gaussian projection almost surely intersects `W` trivially in its kernel; consequently,
   for any matrix `X` with `X.rank ≤ L`, left multiplication by a scaled Gaussian matrix `R`
   almost surely preserves both the right kernel `LinearMap.ker X.mulVecLin` and the matrix rank
   `X.rank`.

## Main declarations

- `Papers.arxiv_2110_01718.jl_lemma_linearMap`
- `Papers.arxiv_2110_01718.random_projection_unit_vector_exp`
- `Papers.arxiv_2110_01718.random_projection_unit_vector`
- `Papers.arxiv_2110_01718.random_projection_unit_vector_combined`
- `Papers.arxiv_2110_01718.measurableSet_disjoint_ker_gaussianProjection`
- `Papers.arxiv_2110_01718.ae_disjoint_ker_gaussianProjection`
- `Papers.arxiv_2110_01718.ae_ker_gaussianScaledMatrix_mul_eq`
- `Papers.arxiv_2110_01718.ae_rank_gaussianScaledMatrix_mul_eq`
- `Papers.arxiv_2110_01718.measureReal_ker_gaussianScaledMatrix_mul_eq_one`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.01718v1`, Section 2.3 and
Section 3.2):

- Theorem 1 (Johnson–Lindenstrauss Lemma, `main.tex:248–253`): `jl_lemma_linearMap`.
- Theorem 2 (Random Projection, `main.tex:254–259`): `random_projection_unit_vector_exp`,
  `random_projection_unit_vector`, `random_projection_unit_vector_combined`.
- Section 3.2 (Algorithm 1, `main.tex:322–340`): `ae_disjoint_ker_gaussianProjection`,
  `ae_ker_gaussianScaledMatrix_mul_eq`, `ae_rank_gaussianScaledMatrix_mul_eq`,
  `measureReal_ker_gaussianScaledMatrix_mul_eq_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_01718

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

/-! ### 1. Johnson–Lindenstrauss Lemma and Distributional Tail Bounds -/

section JohnsonLindenstraussBounds

private lemma eps_sq_div_six_le {ε : ℝ} (hε1 : ε < 1) :
    ε ^ 2 / 6 ≤ ε ^ 2 / 2 - ε ^ 3 / 3 := by
  have hnonneg : 0 ≤ ε ^ 2 * (1 - ε) := mul_nonneg (sq_nonneg ε) (sub_pos.mpr hε1).le
  linarith

/-- **Johnson–Lindenstrauss Lemma**: there exists a universal constant `C > 0` (here `C = 24`)
such that for any `M > 1`, `0 < ε < 1`, and target dimension `L ≥ C * log M / ε^2`, any `M`
vectors in `EuclideanSpace ℝ (Fin N)` admit a linear map into `EuclideanSpace ℝ (Fin L)`
preserving all pairwise squared Euclidean distances within a factor `1 ± ε`. -/
theorem jl_lemma_linearMap :
    ∃ C : ℝ, 0 < C ∧ ∀ {M N L : ℕ}, 1 < M → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      C * Real.log (M : ℝ) / ε ^ 2 ≤ (L : ℝ) →
      ∀ x : Fin M → EuclideanSpace ℝ (Fin N),
        ∃ f : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin L),
          ∀ i j : Fin M,
            (1 - ε) * ‖x i - x j‖ ^ 2 ≤ ‖f (x i) - f (x j)‖ ^ 2 ∧
              ‖f (x i) - f (x j)‖ ^ 2 ≤ (1 + ε) * ‖x i - x j‖ ^ 2 := by
  refine ⟨24, by norm_num, ?_⟩
  intro M N L hM ε hε0 hε1 hL x
  have hM2 : 2 ≤ M := hM
  have hM_gt : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog_nonneg : 0 ≤ Real.log (M : ℝ) := (Real.log_pos hM_gt).le
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hcubic : ε ^ 2 / 6 ≤ ε ^ 2 / 2 - ε ^ 3 / 3 := eps_sq_div_six_le hε1
  have hcubic_pos : 0 < ε ^ 2 / 6 := by positivity
  have hL_dg : 4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3) ≤ (L : ℝ) := by
    calc
      4 * Real.log (M : ℝ) / (ε ^ 2 / 2 - ε ^ 3 / 3)
          ≤ 4 * Real.log (M : ℝ) / (ε ^ 2 / 6) :=
            div_le_div_of_nonneg_left (by positivity) hcubic_pos hcubic
      _ = 24 * Real.log (M : ℝ) / ε ^ 2 := by ring
      _ ≤ (L : ℝ) := hL
  exact ProbabilityTheory.exists_linearMap_johnsonLindenstrauss hM2 hε0 hε1 hL_dg x

/-- **Exponential Random Projection Bound**: for `1 ≤ L`, `0 < ε < 1`, and any unit vector
`x : EuclideanSpace ℝ (Fin N)`, the probability under `Matrix.scaledGaussianMatrixMeasure L N`
that `|‖R.toEuclideanLin x‖^2 - 1| > ε` is at most `2 * exp (-L * ε^2 / 12)`. -/
theorem random_projection_unit_vector_exp {N L : ℕ} (hL : 1 ≤ L) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (x : EuclideanSpace ℝ (Fin N)) (hx : ‖x‖ = 1) :
    (Matrix.scaledGaussianMatrixMeasure L N).real
        {R : Matrix (Fin L) (Fin N) ℝ | ε < |‖R.toEuclideanLin x‖ ^ 2 - 1|} ≤
      2 * Real.exp (-(L : ℝ) * ε ^ 2 / 12) := by
  have hcont_lin : Continuous fun R : Matrix (Fin L) (Fin N) ℝ ↦ R.toEuclideanLin x := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin L ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    change Continuous fun R : Matrix (Fin L) (Fin N) ℝ ↦ ∑ j : Fin N, R i j * x.ofLp j
    fun_prop
  have hcont_err : Continuous fun R : Matrix (Fin L) (Fin N) ℝ ↦
      |‖R.toEuclideanLin x‖ ^ 2 - 1| := ((hcont_lin.norm.pow 2).sub continuous_const).abs
  have hmeas_bad : MeasurableSet
      {R : Matrix (Fin L) (Fin N) ℝ | ε < |‖R.toEuclideanLin x‖ ^ 2 - 1|} :=
    (isOpen_lt continuous_const hcont_err).measurableSet
  have hpre_eq :
      (Matrix.gaussianScaledMatrix L N) ⁻¹'
          {R : Matrix (Fin L) (Fin N) ℝ | ε < |‖R.toEuclideanLin x‖ ^ 2 - 1|} =
        {G : Fin L → Fin N → ℝ |
          ‖ProbabilityTheory.gaussianProjectionLinearMap G x‖ ^ 2 < (1 - ε) * ‖x‖ ^ 2 ∨
            (1 + ε) * ‖x‖ ^ 2 < ‖ProbabilityTheory.gaussianProjectionLinearMap G x‖ ^ 2} := by
    ext G
    simp only [mem_preimage, Set.mem_ofPred_eq, Matrix.gaussianScaledMatrix_toEuclideanLin_eq,
      hx, one_pow, mul_one, lt_abs]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have hmap_eq :
      (Matrix.scaledGaussianMatrixMeasure L N).real
          {R : Matrix (Fin L) (Fin N) ℝ | ε < |‖R.toEuclideanLin x‖ ^ 2 - 1|} =
        (ProbabilityTheory.jlGaussianMatrixMeasure L N).real
          {G : Fin L → Fin N → ℝ |
            ‖ProbabilityTheory.gaussianProjectionLinearMap G x‖ ^ 2 < (1 - ε) * ‖x‖ ^ 2 ∨
              (1 + ε) * ‖x‖ ^ 2 < ‖ProbabilityTheory.gaussianProjectionLinearMap G x‖ ^ 2} := by
    rw [Matrix.scaledGaussianMatrixMeasure_def, measureReal_def, measureReal_def,
      Measure.map_apply (Matrix.measurable_gaussianScaledMatrix L N) hmeas_bad, hpre_eq]
  rw [hmap_eq]
  refine (ProbabilityTheory.measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le
    hL hε0.le hε1 x).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hcubic : ε ^ 2 / 6 ≤ ε ^ 2 / 2 - ε ^ 3 / 3 := eps_sq_div_six_le hε1
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hmul : (L : ℝ) * (ε ^ 2 / 6) ≤ (L : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) :=
    mul_le_mul_of_nonneg_left hcubic hL0
  linarith

/-- **Combined Distributional Random Projection Bound**: there exist universal constants
`C₁ > 0` and `C₂ > 0` (here `C₁ = 48` and `C₂ = 1 / 24`) such that for any `0 < ε < 1 / 2`,
`0 < δ < 1 / 2`, `C₁ * log (1 / δ) / ε^2 ≤ L`, and any unit vector
`x : EuclideanSpace ℝ (Fin N)`, the scaled Gaussian matrix measure simultaneously satisfies
`Pr {R | |‖R.toEuclideanLin x‖^2 - 1| > ε} ≤ δ` and the prefactor-free exponential bound
`Pr {R | |‖R.toEuclideanLin x‖^2 - 1| > ε} ≤ exp (-C₂ * L * ε^2)`. -/
theorem random_projection_unit_vector_combined :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {N L : ℕ} {ε δ : ℝ}, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
        C₁ * Real.log (1 / δ) / ε ^ 2 ≤ (L : ℝ) →
        ∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ = 1 →
          (Matrix.scaledGaussianMatrixMeasure L N).real
              {R : Matrix (Fin L) (Fin N) ℝ | ε < |‖R.toEuclideanLin x‖ ^ 2 - 1|} ≤ δ ∧
          (Matrix.scaledGaussianMatrixMeasure L N).real
              {R : Matrix (Fin L) (Fin N) ℝ | ε < |‖R.toEuclideanLin x‖ ^ 2 - 1|} ≤
            Real.exp (-C₂ * (L : ℝ) * ε ^ 2) := by
  refine ⟨48, 1 / 24, by norm_num, by norm_num, ?_⟩
  intro N L ε δ hε0 hε1 hδ0 hδ1 hL x hx
  have htwo_lt : (2 : ℝ) < 1 / δ := by
    rw [lt_div_iff₀ hδ0]
    linarith
  have hlog2_lt : Real.log 2 < Real.log (1 / δ) := Real.log_lt_log (by norm_num) htwo_lt
  have hlog_pos : 0 < Real.log (1 / δ) :=
    lt_trans (Real.log_pos (by norm_num)) hlog2_lt
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hL_pos_real : (0 : ℝ) < (L : ℝ) :=
    lt_of_lt_of_le (div_pos (by positivity) hε_sq_pos) hL
  have hL_ge_one : 1 ≤ L := Nat.succ_le_of_lt (Nat.cast_pos.mp hL_pos_real)
  have hlog_two_div : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    have hsplit : (2 / δ : ℝ) = 2 * (1 / δ) := by ring
    rw [hsplit, Real.log_mul (by norm_num) (one_div_ne_zero hδ0.ne')]
    linarith
  have hLε : 48 * Real.log (1 / δ) ≤ (L : ℝ) * ε ^ 2 := (div_le_iff₀ hε_sq_pos).mp hL
  have hbase := random_projection_unit_vector_exp hL_ge_one hε0 (by linarith) x hx
  refine ⟨?_, ?_⟩
  · have hexp_arg : -(L : ℝ) * ε ^ 2 / 12 ≤ Real.log (δ / 2) := by
      have hlog_neg : Real.log (δ / 2) = -Real.log (2 / δ) := by
        rw [Real.log_div hδ0.ne' (by norm_num), Real.log_div (by norm_num) hδ0.ne']
        ring
      rw [hlog_neg]
      linarith
    refine hbase.trans ?_
    calc
      2 * Real.exp (-(L : ℝ) * ε ^ 2 / 12)
          ≤ 2 * Real.exp (Real.log (δ / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by norm_num)
      _ = 2 * (δ / 2) := by rw [Real.exp_log (by positivity)]
      _ = δ := by ring
  · refine hbase.trans ?_
    calc
      2 * Real.exp (-(L : ℝ) * ε ^ 2 / 12)
          = Real.exp (Real.log 2) * Real.exp (-(L : ℝ) * ε ^ 2 / 12) := by
            rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 2 + (-(L : ℝ) * ε ^ 2 / 12)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / 24 : ℝ) * (L : ℝ) * ε ^ 2) :=
          Real.exp_le_exp.mpr (by linarith)

/-- **Distributional Random Projection Bound**: there exists `C > 0` (here `C = 48`) such that
for any `0 < ε < 1 / 2`, `0 < δ < 1 / 2`, `C * log (1 / δ) / ε^2 ≤ L`, and any unit vector
`x : EuclideanSpace ℝ (Fin N)`, the scaled Gaussian matrix measure satisfies
`Pr {R | |‖R.toEuclideanLin x‖^2 - 1| > ε} ≤ δ`. -/
theorem random_projection_unit_vector :
    ∃ C : ℝ, 0 < C ∧ ∀ {N L : ℕ} {ε δ : ℝ}, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
      C * Real.log (1 / δ) / ε ^ 2 ≤ (L : ℝ) →
      ∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ = 1 →
        (Matrix.scaledGaussianMatrixMeasure L N).real
            {R : Matrix (Fin L) (Fin N) ℝ | ε < |‖R.toEuclideanLin x‖ ^ 2 - 1|} ≤ δ := by
  obtain ⟨C₁, _, hC₁, _, h⟩ := random_projection_unit_vector_combined
  exact ⟨C₁, hC₁, fun hε0 hε1 hδ0 hδ1 hL x hx ↦ (h hε0 hε1 hδ0 hδ1 hL x hx).1⟩

end JohnsonLindenstraussBounds

/-! ### 2. Almost-Sure Kernel Disjointness for Gaussian Projections -/

section GaussianKernelDisjointness

private noncomputable def rowDotFunctional {N : ℕ} (g : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ where
  toFun v := ∑ j : Fin N, g j * v j
  map_add' u v := by
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rowDotFunctional_apply {N : ℕ} (g : Fin N → ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    rowDotFunctional g v = ∑ j : Fin N, g j * v j :=
  rfl

private lemma mem_ker_gaussianProjectionLinearMap_iff {L N : ℕ} (G : Fin L → Fin N → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G) ↔
      ∀ i : Fin L, rowDotFunctional (G i) v = 0 := by
  rw [LinearMap.mem_ker]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [Subsingleton.elim (ProbabilityTheory.gaussianProjectionLinearMap G v) 0]
  · have hscale : (1 / Real.sqrt (L : ℝ)) ≠ 0 := by
      have hpos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
      exact one_div_ne_zero hpos.ne'
    constructor
    · intro hv i
      have hvi := congrArg (fun u : EuclideanSpace ℝ (Fin L) ↦ u i) hv
      rw [ProbabilityTheory.gaussianProjectionLinearMap_apply, PiLp.zero_apply,
        mul_eq_zero] at hvi
      exact hvi.resolve_left hscale
    · intro hv
      apply WithLp.ofLp_injective 2
      ext i
      change (ProbabilityTheory.gaussianProjectionLinearMap G v) i = 0
      rw [ProbabilityTheory.gaussianProjectionLinearMap_apply, ← rowDotFunctional_apply, hv i,
        mul_zero]

private lemma det_transpose_mul_self_ne_zero_iff {L r : ℕ} (M : Matrix (Fin L) (Fin r) ℝ) :
    (Mᵀ * M).det ≠ 0 ↔ Function.Injective M.mulVec := by
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff.not, not_exists]
  constructor
  · intro hne
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
      ← Matrix.ker_mulVecLin_transpose_mul_self M, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    exact hne v ⟨hv0, hv⟩
  · intro hinj v ⟨hv0, hv⟩
    apply hv0
    have hv_ker : v ∈ LinearMap.ker (Mᵀ * M).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hv
    rw [Matrix.ker_mulVecLin_transpose_mul_self M, LinearMap.mem_ker,
      Matrix.mulVecLin_apply] at hv_ker
    exact hinj (hv_ker.trans M.mulVec_zero.symm)

private lemma disjoint_ker_gaussianProjection_iff_det_ne_zero {L N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (G : Fin L → Fin N → ℝ) :
    let r := Module.finrank ℝ W
    let b := Module.finBasis ℝ W
    let B : Matrix (Fin N) (Fin r) ℝ :=
      Matrix.of fun j k ↦ (b k : EuclideanSpace ℝ (Fin N)) j
    W ⊓ LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G) = ⊥ ↔
      ((Matrix.of G * B)ᵀ * (Matrix.of G * B)).det ≠ 0 := by
  intro r b B
  let M : Matrix (Fin L) (Fin r) ℝ := Matrix.of G * B
  rw [det_transpose_mul_self_ne_zero_iff M]
  have hmulVec_coord : ∀ (c : Fin r → ℝ) (i : Fin L),
      rowDotFunctional (G i) (∑ k : Fin r, c k • (b k : EuclideanSpace ℝ (Fin N))) =
        (M *ᵥ c) i := by
    intro c i
    rw [rowDotFunctional_apply, Matrix.mulVec, dotProduct]
    have hsum_apply : ∀ j : Fin N,
        (∑ k : Fin r, c k • (b k : EuclideanSpace ℝ (Fin N))) j =
          ∑ k : Fin r, c k * (b k : EuclideanSpace ℝ (Fin N)) j := fun j ↦ by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [smul_eq_mul]
    simp_rw [hsum_apply]
    simp only [M, Matrix.mul_apply, Matrix.of_apply, B]
    calc
      ∑ j : Fin N, G i j * ∑ k : Fin r, c k * (b k : EuclideanSpace ℝ (Fin N)) j
          = ∑ j : Fin N, ∑ k : Fin r, G i j * (b k : EuclideanSpace ℝ (Fin N)) j * c k := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin r, (∑ j : Fin N, G i j * (b k : EuclideanSpace ℝ (Fin N)) j) * c k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
  have hsub_inj :
      W ⊓ LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G) = ⊥ ↔
        ∀ c : Fin r → ℝ, M *ᵥ c = 0 → c = 0 := by
    rw [Submodule.eq_bot_iff]
    constructor
    · intro h c hc
      let w : W := ∑ k : Fin r, c k • b k
      have hw_val : (w : EuclideanSpace ℝ (Fin N)) =
          ∑ k : Fin r, c k • (b k : EuclideanSpace ℝ (Fin N)) := by
        simp [w]
      have hw_ker : (w : EuclideanSpace ℝ (Fin N)) ∈
          LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G) := by
        rw [mem_ker_gaussianProjectionLinearMap_iff]
        intro i
        rw [hw_val, hmulVec_coord]
        exact congrFun hc i
      have hw0 : (w : EuclideanSpace ℝ (Fin N)) = 0 :=
        h (w : EuclideanSpace ℝ (Fin N)) ⟨w.2, hw_ker⟩
      have hw_sub : w = 0 := Subtype.ext hw0
      ext k
      have hk := congrArg (fun x : W ↦ b.repr x k) hw_sub
      simpa [w, map_sum, map_smul, Finsupp.coe_smul, Module.Basis.repr_self,
        Finsupp.single_apply] using hk
    · intro hc w ⟨hwW, hwker⟩
      let c : Fin r → ℝ := fun k ↦ b.repr ⟨w, hwW⟩ k
      have hw_eq : w = ∑ k : Fin r, c k • (b k : EuclideanSpace ℝ (Fin N)) := by
        have hrepr : (⟨w, hwW⟩ : W) = ∑ k : Fin r, c k • b k := (b.sum_repr ⟨w, hwW⟩).symm
        exact (congrArg Subtype.val hrepr).trans (by simp)
      have hMc : M *ᵥ c = 0 := by
        ext i
        rw [← hmulVec_coord, ← hw_eq]
        exact (mem_ker_gaussianProjectionLinearMap_iff G w).mp hwker i
      have hc0 := hc c hMc
      rw [hw_eq]
      simp [hc0]
  rw [hsub_inj]
  constructor
  · intro h c₁ c₂ h12
    have hsub0 : M *ᵥ (c₁ - c₂) = 0 := by
      rw [Matrix.mulVec_sub, h12, sub_self]
    exact sub_eq_zero.mp (h (c₁ - c₂) hsub0)
  · intro hinj c hc
    exact hinj (hc.trans M.mulVec_zero.symm)

/-- For any subspace `W ≤ EuclideanSpace ℝ (Fin N)` and target dimension `L`, the set of
Gaussian matrices whose projection has trivial intersection with `W` is Borel measurable. -/
theorem measurableSet_disjoint_ker_gaussianProjection (L N : ℕ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    MeasurableSet
      {G : Fin L → Fin N → ℝ |
        W ⊓ LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G) = ⊥} := by
  let r := Module.finrank ℝ W
  let b := Module.finBasis ℝ W
  let B : Matrix (Fin N) (Fin r) ℝ :=
    Matrix.of fun j k ↦ (b k : EuclideanSpace ℝ (Fin N)) j
  have hset :
      {G : Fin L → Fin N → ℝ |
          W ⊓ LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G) = ⊥} =
        {G : Fin L → Fin N → ℝ | ((Matrix.of G * B)ᵀ * (Matrix.of G * B)).det ≠ 0} := by
    ext G
    exact disjoint_ker_gaussianProjection_iff_det_ne_zero W G
  rw [hset]
  have hcont_mat :
      Continuous fun G : Fin L → Fin N → ℝ ↦ (Matrix.of G * B)ᵀ * (Matrix.of G * B) := by
    refine continuous_matrix fun k₁ k₂ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  exact (isOpen_ne (x := (0 : ℝ))).preimage hcont_mat.matrix_det |>.measurableSet

/-- **Almost-Sure Kernel Disjointness for Gaussian Projections**: for any subspace
`W : Submodule ℝ (EuclideanSpace ℝ (Fin N))` with `Module.finrank ℝ W ≤ L`, almost every
standard Gaussian matrix `G` satisfies
`W ⊓ LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G) = ⊥`. -/
theorem ae_disjoint_ker_gaussianProjection {L N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hW : Module.finrank ℝ W ≤ L) :
    ∀ᵐ G ∂ProbabilityTheory.jlGaussianMatrixMeasure L N,
      W ⊓ LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G) = ⊥ := by
  induction L generalizing W with
  | zero =>
    have hW0 : Module.finrank ℝ W = 0 := Nat.eq_zero_of_le_zero hW
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
    exact Filter.Eventually.of_forall fun G ↦ by simp [hWbot]
  | succ L ih =>
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ W) with hW0 | hW_pos
    · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
      exact Filter.Eventually.of_forall fun G ↦ by simp [hWbot]
    · have hW_ne_bot : W ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hW_pos
        exact Nat.lt_irrefl 0 hW_pos
      obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne_bot
      let μRow : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal (0 : ℝ) 1
      let e : (Fin (L + 1) → Fin N → ℝ) ≃ᵐ (Fin N → ℝ) × (Fin L → Fin N → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ Fin N → ℝ) 0
      have he : MeasurePreserving e (ProbabilityTheory.jlGaussianMatrixMeasure (L + 1) N)
          (μRow.prod (ProbabilityTheory.jlGaussianMatrixMeasure L N)) := by
        rw [ProbabilityTheory.jlGaussianMatrixMeasure_def (L + 1) N,
          ProbabilityTheory.jlGaussianMatrixMeasure_def L N]
        exact measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) ↦ μRow) 0
      have hmeas_good : MeasurableSet
          {G : Fin (L + 1) → Fin N → ℝ |
            W ⊓ LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G) = ⊥} :=
        measurableSet_disjoint_ker_gaussianProjection (L + 1) N W
      have hae_row : ∀ᵐ g₀ ∂μRow, rowDotFunctional g₀ w₀ ≠ 0 := by
        have hdot : HasLaw (fun g : Fin N → ℝ ↦ rowDotFunctional g w₀)
            (gaussianReal 0 (‖w₀‖₊ ^ 2)) μRow := by
          simpa [rowDotFunctional_apply] using
            ProbabilityTheory.hasLaw_dotProduct_pi_gaussianReal w₀
        have hvar_ne : ‖w₀‖₊ ^ 2 ≠ 0 := by
          simp [hw₀_ne]
        have : NullSingletonClass (gaussianReal (0 : ℝ) (‖w₀‖₊ ^ 2)) :=
          ProbabilityTheory.nullSingletonClass_gaussianReal hvar_ne
        have hmeas_dot : Measurable (fun g : Fin N → ℝ ↦ rowDotFunctional g w₀) :=
          Finset.measurable_sum Finset.univ fun j _ ↦
            (measurable_pi_apply j).mul measurable_const
        have hnull : μRow {g₀ : Fin N → ℝ | ¬ rowDotFunctional g₀ w₀ ≠ 0} = 0 := by
          have hpre : {g₀ : Fin N → ℝ | ¬ rowDotFunctional g₀ w₀ ≠ 0} =
              (fun g ↦ rowDotFunctional g w₀) ⁻¹' {0} := by
            ext g₀
            simp
          rw [hpre, ← Measure.map_apply hmeas_dot (measurableSet_singleton 0), hdot.map_eq,
            measure_singleton]
        exact ae_iff.mpr hnull
      have hmeas_prod : MeasurableSet
          {p : (Fin N → ℝ) × (Fin L → Fin N → ℝ) |
            W ⊓ LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap (e.symm p)) = ⊥} :=
        hmeas_good.preimage e.symm.measurable
      have hae_prod : ∀ᵐ p ∂μRow.prod (ProbabilityTheory.jlGaussianMatrixMeasure L N),
          W ⊓ LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap (e.symm p)) = ⊥ := by
        rw [Measure.ae_prod_iff_ae_ae hmeas_prod]
        filter_upwards [hae_row] with g₀ hg₀
        let W' : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := W ⊓ LinearMap.ker (rowDotFunctional g₀)
        have hw₀_not : w₀ ∉ W' := by
          intro hw'
          exact hg₀ (LinearMap.mem_ker.mp hw'.2)
        have hW'_lt : W' < W :=
          lt_of_le_of_ne inf_le_left fun hEq ↦ hw₀_not (hEq ▸ hw₀_mem)
        have hW'_fin : Module.finrank ℝ W' ≤ L := by
          have hlt := Submodule.finrank_lt_finrank_of_lt hW'_lt
          omega
        filter_upwards [ih W' hW'_fin] with G' hG'
        have hker_eq :
            LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap (e.symm (g₀, G'))) =
              LinearMap.ker (rowDotFunctional g₀) ⊓
                LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G') := by
          ext v
          rw [Submodule.mem_inf, mem_ker_gaussianProjectionLinearMap_iff,
            mem_ker_gaussianProjectionLinearMap_iff, LinearMap.mem_ker, Fin.forall_fin_succ]
          have he0 : e.symm (g₀, G') 0 = g₀ := by
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have he_succ : ∀ i : Fin L, e.symm (g₀, G') i.succ = G' i := fun i ↦ by
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          simp only [he0, he_succ]
        rw [hker_eq, ← inf_assoc]
        exact hG'
      rw [← he.symm.map_eq]
      rw [ae_map_iff e.symm.measurable.aemeasurable hmeas_good]
      exact hae_prod

/-- The `jlGaussianMatrixMeasure L N` real measure of the set of projections whose kernel is
disjoint from a subspace `W` of dimension at most `L` is `1`. -/
theorem measureReal_disjoint_ker_gaussianProjection_eq_one {L N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hW : Module.finrank ℝ W ≤ L) :
    (ProbabilityTheory.jlGaussianMatrixMeasure L N).real
        {G : Fin L → Fin N → ℝ |
          W ⊓ LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G) = ⊥} = 1 := by
  have hmeas := measurableSet_disjoint_ker_gaussianProjection L N W
  have hae := ae_disjoint_ker_gaussianProjection W hW
  have hprob : (ProbabilityTheory.jlGaussianMatrixMeasure L N)
      {G : Fin L → Fin N → ℝ |
        W ⊓ LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G) = ⊥} = 1 :=
    (mem_ae_iff_prob_eq_one hmeas).mp hae
  rw [measureReal_def, hprob, ENNReal.toReal_one]

end GaussianKernelDisjointness

/-! ### 3. Almost-Sure Kernel and Rank Preservation for Data Matrices -/

section MatrixKernelAndRankPreservation

/-- For any matrix `X : Matrix (Fin N) (Fin M) ℝ` and row dimension `L`, the set of matrices `R`
satisfying `LinearMap.ker (R * X).mulVecLin = LinearMap.ker X.mulVecLin` is Borel measurable. -/
theorem measurableSet_ker_mulVecLin_eq (L N M : ℕ) (X : Matrix (Fin N) (Fin M) ℝ) :
    MeasurableSet
      {R : Matrix (Fin L) (Fin N) ℝ |
        LinearMap.ker (R * X).mulVecLin = LinearMap.ker X.mulVecLin} := by
  obtain ⟨L₀, C₀, hX_eq⟩ := Matrix.exists_eq_mul_fin_rank X
  have hL₀_ge : X.rank ≤ L₀.rank := by
    conv_lhs => rw [hX_eq]
    exact Matrix.rank_mul_le_left L₀ C₀
  have hL₀_rank : L₀.rank = Fintype.card (Fin X.rank) :=
    le_antisymm L₀.rank_le_card_width (by simpa [Fintype.card_fin] using hL₀_ge)
  have hC₀_ge : X.rank ≤ C₀.rank := by
    conv_lhs => rw [hX_eq]
    exact Matrix.rank_mul_le_right L₀ C₀
  have hC₀_rank : C₀.rank = Fintype.card (Fin X.rank) :=
    le_antisymm C₀.rank_le_card_height (by simpa [Fintype.card_fin] using hC₀_ge)
  have hL₀_inj : Function.Injective L₀.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective L₀).mp hL₀_rank
  have hC₀_range : LinearMap.range C₀.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    exact hC₀_rank
  have hC₀_surj : Function.Surjective C₀.mulVec := by
    intro u
    have hu : u ∈ LinearMap.range C₀.mulVecLin := hC₀_range ▸ Submodule.mem_top
    simpa [LinearMap.mem_range, Matrix.mulVecLin_apply] using hu
  have hset :
      {R : Matrix (Fin L) (Fin N) ℝ |
          LinearMap.ker (R * X).mulVecLin = LinearMap.ker X.mulVecLin} =
        {R : Matrix (Fin L) (Fin N) ℝ | ((R * L₀)ᵀ * (R * L₀)).det ≠ 0} := by
    ext R
    simp only [Set.mem_ofPred_eq]
    rw [det_transpose_mul_self_ne_zero_iff (R * L₀)]
    constructor
    · intro hker u₁ u₂ h12
      have hsub : (R * L₀) *ᵥ (u₁ - u₂) = 0 := by
        rw [Matrix.mulVec_sub, h12, sub_self]
      obtain ⟨v, hv⟩ := hC₀_surj (u₁ - u₂)
      have hv_ker : v ∈ LinearMap.ker (R * X).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hX_eq, ← Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, hv]
        exact hsub
      rw [hker, LinearMap.mem_ker, Matrix.mulVecLin_apply, hX_eq,
        ← Matrix.mulVec_mulVec] at hv_ker
      have hv0 : C₀ *ᵥ v = 0 := hL₀_inj (hv_ker.trans L₀.mulVec_zero.symm)
      exact sub_eq_zero.mp (hv.symm.trans hv0)
    · intro hinj
      ext v
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      constructor
      · intro hRX
        rw [hX_eq, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at hRX
        have hCv : C₀ *ᵥ v = 0 := hinj (hRX.trans (R * L₀).mulVec_zero.symm)
        rw [hX_eq, ← Matrix.mulVec_mulVec, hCv, Matrix.mulVec_zero]
      · intro hX0
        rw [← Matrix.mulVec_mulVec, hX0, Matrix.mulVec_zero]
  rw [hset]
  have hcont_mat : Continuous fun R : Matrix (Fin L) (Fin N) ℝ ↦ (R * L₀)ᵀ * (R * L₀) := by
    refine continuous_matrix fun k₁ k₂ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  exact (isOpen_ne (x := (0 : ℝ))).preimage hcont_mat.matrix_det |>.measurableSet

private lemma ker_mul_eq_of_disjoint_range {L N M : ℕ} (R : Matrix (Fin L) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ)
    (hdisj : LinearMap.range X.toEuclideanLin ⊓ LinearMap.ker R.toEuclideanLin = ⊥) :
    LinearMap.ker (R * X).mulVecLin = LinearMap.ker X.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hRX
    let v' : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 v
    let w : EuclideanSpace ℝ (Fin N) := X.toEuclideanLin v'
    have hw_range : w ∈ LinearMap.range X.toEuclideanLin := ⟨v', rfl⟩
    have hw_ker : w ∈ LinearMap.ker R.toEuclideanLin := by
      rw [LinearMap.mem_ker]
      apply WithLp.ofLp_injective 2
      change R *ᵥ (X *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec]
      exact hRX
    have hw0 : w = 0 := (Submodule.eq_bot_iff _).mp hdisj w ⟨hw_range, hw_ker⟩
    have hX0 := congrArg WithLp.ofLp hw0
    simpa [w, v', Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hX0
  · intro hX0
    rw [← Matrix.mulVec_mulVec, hX0, Matrix.mulVec_zero]

/-- **Almost-Sure Kernel Preservation under Gaussian Sketching**: if
`X : Matrix (Fin N) (Fin M) ℝ` satisfies `X.rank ≤ L`, then for almost every `R` under
`Matrix.scaledGaussianMatrixMeasure L N`,
`LinearMap.ker (R * X).mulVecLin = LinearMap.ker X.mulVecLin`. -/
theorem ae_ker_gaussianScaledMatrix_mul_eq {L N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (hX : X.rank ≤ L) :
    ∀ᵐ R ∂Matrix.scaledGaussianMatrixMeasure L N,
      LinearMap.ker (R * X).mulVecLin = LinearMap.ker X.mulVecLin := by
  have hmeas := measurableSet_ker_mulVecLin_eq L N M X
  rw [Matrix.scaledGaussianMatrixMeasure_def,
    ae_map_iff (Matrix.measurable_gaussianScaledMatrix L N).aemeasurable hmeas]
  have hfin : Module.finrank ℝ (LinearMap.range X.toEuclideanLin) ≤ L := by
    rwa [← Matrix.rank_eq_finrank_range_toEuclideanLin]
  filter_upwards [ae_disjoint_ker_gaussianProjection (LinearMap.range X.toEuclideanLin) hfin]
    with G hG
  refine ker_mul_eq_of_disjoint_range (Matrix.gaussianScaledMatrix L N G) X ?_
  have hker_eq :
      LinearMap.ker (Matrix.gaussianScaledMatrix L N G).toEuclideanLin =
        LinearMap.ker (ProbabilityTheory.gaussianProjectionLinearMap G) := by
    ext v
    simp [LinearMap.mem_ker, Matrix.gaussianScaledMatrix_toEuclideanLin_eq]
  rwa [hker_eq]

/-- **Almost-Sure Rank Preservation under Gaussian Sketching**: if `X : Matrix (Fin N) (Fin M) ℝ`
satisfies `X.rank ≤ L`, then for almost every `R` under `Matrix.scaledGaussianMatrixMeasure L N`,
`(R * X).rank = X.rank`. -/
theorem ae_rank_gaussianScaledMatrix_mul_eq {L N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (hX : X.rank ≤ L) :
    ∀ᵐ R ∂Matrix.scaledGaussianMatrixMeasure L N, (R * X).rank = X.rank := by
  filter_upwards [ae_ker_gaussianScaledMatrix_mul_eq X hX] with R hR
  refine add_left_injective (Module.finrank ℝ (LinearMap.ker X.mulVecLin)) ?_
  calc
    (R * X).rank + Module.finrank ℝ (LinearMap.ker X.mulVecLin)
        = Module.finrank ℝ (LinearMap.range (R * X).mulVecLin) +
            Module.finrank ℝ (LinearMap.ker (R * X).mulVecLin) := by
          rw [Matrix.rank, hR]
    _ = Module.finrank ℝ (Fin M → ℝ) := (R * X).mulVecLin.finrank_range_add_finrank_ker
    _ = Module.finrank ℝ (LinearMap.range X.mulVecLin) +
          Module.finrank ℝ (LinearMap.ker X.mulVecLin) :=
        X.mulVecLin.finrank_range_add_finrank_ker.symm
    _ = X.rank + Module.finrank ℝ (LinearMap.ker X.mulVecLin) := rfl

/-- The `Matrix.scaledGaussianMatrixMeasure L N` real measure of the set of matrices `R`
preserving the right kernel of `X` (`X.rank ≤ L`) is `1`. -/
theorem measureReal_ker_gaussianScaledMatrix_mul_eq_one {L N M : ℕ}
    (X : Matrix (Fin N) (Fin M) ℝ) (hX : X.rank ≤ L) :
    (Matrix.scaledGaussianMatrixMeasure L N).real
        {R : Matrix (Fin L) (Fin N) ℝ |
          LinearMap.ker (R * X).mulVecLin = LinearMap.ker X.mulVecLin} = 1 := by
  have hmeas := measurableSet_ker_mulVecLin_eq L N M X
  have hae := ae_ker_gaussianScaledMatrix_mul_eq X hX
  have hprob : (Matrix.scaledGaussianMatrixMeasure L N)
      {R : Matrix (Fin L) (Fin N) ℝ |
        LinearMap.ker (R * X).mulVecLin = LinearMap.ker X.mulVecLin} = 1 :=
    (mem_ae_iff_prob_eq_one hmeas).mp hae
  rw [measureReal_def, hprob, ENNReal.toReal_one]

end MatrixKernelAndRankPreservation

end Papers.arxiv_2110_01718
