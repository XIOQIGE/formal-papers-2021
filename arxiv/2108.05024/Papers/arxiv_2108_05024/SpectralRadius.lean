module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyudmila Grigoryeva, Allen Hart, Juan-Pablo
   Ortega, "Learning strange attractors with reservoir systems", arXiv:2108.05024,
   https://arxiv.org/abs/2108.05024, DOI: https://doi.org/10.1088/1361-6544/ace492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05024.LinearReservoirDefs
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Spectral Radius Bounds and Neumann Series for Linear Reservoir Systems

This file establishes spectral radius equivalence, exponential operator-norm decay, Neumann series
expansions, and periodic-point spectral bounds for real connectivity matrices
`A : Matrix (Fin N) (Fin N) ℝ`, supporting Sections 2–4 of Grigoryeva, Hart, and Ortega
(*Learning strange attractors with reservoir systems*, `arXiv:2108.05024`).

## Main declarations

* `spectralRadius_map_ofReal_eq_gelfandRadius`, `gelfandRadius_matrixCLM_eq`: identification of
  complexified spectral radius with `gelfandRadius (matrixCLM A)`.
* `norm_pow_le_of_spectralRadius_lt`, `summable_norm_matrixCLM_pow`,
  `linearGS_summable_of_spectralRadius_lt_one`: exponential decay and series convergence for
  `\rho(A) < 1`.
* `isUnit_one_sub_matrixCLM`, `hasSum_pow_matrixCLM_eq_inverse`,
  `isUnit_one_sub_of_spectralRadius_lt_one`, `hasSum_pow_eq_inv_one_sub`,
  `spectralRadius_pow_lt_one`, `isUnit_one_sub_pow_of_spectralRadius_lt_one`: Neumann series and
  power stability.
* `spectralRadius_smul_pow_lt_one_of_min`: periodic-orbit spectral bound `(I - \lambda_j A^n)^{-1}`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 2 (`RC21.tex:258-271`): `norm_pow_le_of_spectralRadius_lt`,
    `summable_norm_matrixCLM_pow`, `linearGS_summable_of_spectralRadius_lt_one`,
    `norm_matrixCLM_pow_le_block`.
  - Section 3 (`RC21.tex:350-363`, eq. `funny inverse for per`):
    `isUnit_one_sub_of_spectralRadius_lt_one`, `hasSum_pow_eq_inv_one_sub`,
    `spectralRadius_smul_pow_lt_one_of_min`.
  - Section 4 (`RC21.tex:608-613`): `spectralRadius_pow_lt_one`,
    `isUnit_one_sub_pow_of_spectralRadius_lt_one`, `isUnit_one_sub_matrixCLM_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2108_05024

open Filter Manifold Metric Set Topology
open scoped Manifold NNReal

section SpectralRadius

private theorem norm_toEuclideanCLM_map_ofReal_aux {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (B.map Complex.ofRealHom)‖ = ‖matrixCLM B‖ := by
  set Bℂ := B.map Complex.ofRealHom
  set Tℂ := Matrix.toEuclideanCLM (𝕜 := ℂ) Bℂ
  set T := matrixCLM B
  refine le_antisymm ?_ ?_
  · refine Tℂ.opNorm_le_bound (norm_nonneg T) fun z ↦ ?_
    let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ (z i).re
    let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ (z i).im
    have hz_sq : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, u, v, Complex.sq_norm,
        Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hTz_sq : ‖Tℂ z‖ ^ 2 = ‖T u‖ ^ 2 + ‖T v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hcoord : ∀ i : Fin N,
          Tℂ z i = ((T u i : ℝ) : ℂ) + Complex.I * ((T v i : ℝ) : ℂ) := by
        intro i
        rw [Matrix.toEuclideanCLM_apply_apply, matrixCLM_apply]
        simp only [Matrix.mulVec, dotProduct, Bℂ, Matrix.map_apply,
          Complex.ofRealHom_eq_coe, u, v]
        trans ∑ j : Fin N, ((B i j * (z j).re : ℝ) : ℂ) +
            Complex.I * ∑ j : Fin N, ((B i j * (z j).im : ℝ) : ℂ)
        · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_lhs => rw [← Complex.re_add_im (z j)]
          push_cast
          ring
        · simp [T, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoord i, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add]
      ring
    have hbound : ‖Tℂ z‖ ^ 2 ≤ (‖T‖ * ‖z‖) ^ 2 := by
      rw [hTz_sq, mul_pow, hz_sq, mul_add]
      have hu : ‖T u‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u) 2
      have hv : ‖T v‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm v) 2
      exact add_le_add hu hv
    exact le_of_sq_le_sq hbound (mul_nonneg (norm_nonneg T) (norm_nonneg z))
  · refine T.opNorm_le_bound (norm_nonneg Tℂ) fun x ↦ ?_
    let xℂ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i ↦ (x i : ℂ)
    have hx_norm : ‖xℂ‖ = ‖x‖ := by
      apply le_antisymm <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
      · simp [EuclideanSpace.norm_sq_eq, xℂ]
      · simp [EuclideanSpace.norm_sq_eq, xℂ]
    have hTx : ‖T x‖ = ‖Tℂ xℂ‖ := by
      have hcoord : ∀ i : Fin N, Tℂ xℂ i = ((T x i : ℝ) : ℂ) := by
        intro i
        rw [Matrix.toEuclideanCLM_apply_apply, matrixCLM_apply]
        simp only [Matrix.mulVec, dotProduct, Bℂ, Matrix.map_apply,
          Complex.ofRealHom_eq_coe, xℂ]
        push_cast
        rfl
      apply le_antisymm <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
      · simp [EuclideanSpace.norm_sq_eq, hcoord]
      · simp [EuclideanSpace.norm_sq_eq, hcoord]
    rw [hTx, ← hx_norm]
    exact Tℂ.le_opNorm xℂ

/-- The operator norm of `(matrixCLM A) ^ j` equals the operator norm of `matrixCLM (A ^ j)` and
the complexified operator norm `‖Matrix.toEuclideanCLM (A.map Complex.ofRealHom) ^ j‖`. -/
theorem norm_matrixCLM_pow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (j : ℕ) :
    ‖matrixCLM A ^ j‖ = ‖matrixCLM (A ^ j)‖ := by
  rw [← matrixCLM_pow]

/-- Complexification preserves the operator norm of powers of `matrixCLM A`. -/
theorem norm_toEuclideanCLM_pow_map_ofReal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (j : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofRealHom) ^ j‖ = ‖matrixCLM A ^ j‖ := by
  rw [← map_pow, ← Matrix.map_pow]
  simpa only [matrixCLM_pow] using norm_toEuclideanCLM_map_ofReal_aux (A ^ j)

/-- The spectral radius of `A.map Complex.ofRealHom` equals
`ENNReal.ofReal (gelfandRadius (matrixCLM A))`. -/
theorem spectralRadius_map_ofReal_eq_gelfandRadius {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    spectralRadius ℂ (A.map Complex.ofRealHom) = ENNReal.ofReal (gelfandRadius (matrixCLM A)) := by
  let Tℂ := Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofRealHom)
  have hspec : spectralRadius ℂ (A.map Complex.ofRealHom) = spectralRadius ℂ Tℂ := by
    have hsp : spectrum ℂ Tℂ = spectrum ℂ (A.map Complex.ofRealHom) :=
      AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toAlgEquiv
        (A.map Complex.ofRealHom)
    simp only [spectralRadius_eq_of_unital, hsp]
  rw [hspec, spectrum.spectralRadius_eq_gelfandRadius]
  congr 1
  exact gelfandRadius_eq_of_norm_pow_eq (norm_toEuclideanCLM_pow_map_ofReal A)

/-- For a real square matrix `A`, `gelfandRadius (matrixCLM A)` equals
`(spectralRadius ℂ (A.map Complex.ofRealHom)).toReal`. -/
theorem gelfandRadius_matrixCLM_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    gelfandRadius (matrixCLM A) = (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal := by
  rw [spectralRadius_map_ofReal_eq_gelfandRadius,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]

/-- If `spectralRadius ℂ (A.map Complex.ofRealHom) < ENNReal.ofReal r` with `0 < r`, then
`gelfandRadius (matrixCLM A) < r` and `‖matrixCLM A ^ j‖ ≤ K * r ^ j` for some `K > 0`. -/
theorem norm_pow_le_of_spectralRadius_lt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {r : ℝ}
    (hr0 : 0 < r) (hr : spectralRadius ℂ (A.map Complex.ofRealHom) < ENNReal.ofReal r) :
    gelfandRadius (matrixCLM A) < r ∧
      ∃ K > 0, ∀ j : ℕ, ‖matrixCLM A ^ j‖ ≤ K * r ^ j := by
  rw [spectralRadius_map_ofReal_eq_gelfandRadius, ENNReal.ofReal_lt_ofReal_iff hr0] at hr
  exact ⟨hr, norm_pow_le_mul_pow_of_gelfandRadius_lt (matrixCLM A) hr⟩

/-- If `spectralRadius ℂ (A.map Complex.ofRealHom) < 1`, then `fun j ↦ ‖matrixCLM A ^ j‖` is
summable. -/
theorem summable_norm_matrixCLM_pow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    Summable (fun j : ℕ ↦ ‖matrixCLM A ^ j‖) := by
  have hgr : gelfandRadius (matrixCLM A) < 1 := by
    rw [spectralRadius_map_ofReal_eq_gelfandRadius] at hA
    exact ENNReal.ofReal_lt_one.mp hA
  let r : ℝ := (gelfandRadius (matrixCLM A) + 1) / 2
  have hr0 : 0 < r := by
    have h0 := gelfandRadius_nonneg (matrixCLM A)
    dsimp [r]
    linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hgr_lt : gelfandRadius (matrixCLM A) < r := by dsimp [r]; linarith
  obtain ⟨K, _, hK⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (matrixCLM A) hgr_lt
  have hgeom : Summable (fun j : ℕ ↦ K * r ^ j) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left K
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hK hgeom

/-- Under `spectralRadius ℂ (A.map Complex.ofRealHom) < 1` and bounded observations `\omega`, the
`linearGS` series is summable everywhere. -/
theorem linearGS_summable_of_spectralRadius_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞} {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → ℝ)
    (hA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hbdd : BddAbove (Set.range fun m : M ↦ ‖ω m‖)) (m : M) :
    Summable (fun j : ℕ ↦ ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C) := by
  obtain ⟨Kω, hKω⟩ := hbdd
  have hsum : Summable (fun j : ℕ ↦ Kω * ‖C‖ * ‖matrixCLM A ^ j‖) :=
    (summable_norm_matrixCLM_pow A hA).mul_left (Kω * ‖C‖)
  refine Summable.of_norm_bounded hsum fun j ↦ ?_
  rw [norm_smul]
  have hωj : ‖ω ((φ.toEquiv ^ (-(j : ℤ))) m)‖ ≤ Kω := hKω ⟨_, rfl⟩
  have hCj : ‖(matrixCLM A ^ j) C‖ ≤ ‖matrixCLM A ^ j‖ * ‖C‖ := (matrixCLM A ^ j).le_opNorm C
  calc ‖ω ((φ.toEquiv ^ (-(j : ℤ))) m)‖ * ‖(matrixCLM A ^ j) C‖
      ≤ Kω * (‖matrixCLM A ^ j‖ * ‖C‖) :=
        mul_le_mul hωj hCj (norm_nonneg _) (le_trans (norm_nonneg _) hωj)
    _ = Kω * ‖C‖ * ‖matrixCLM A ^ j‖ := by ring

private theorem isUnit_one_sub_and_hasSum_of_summable {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] {x : R} (hx : Summable (fun k : ℕ ↦ x ^ k)) :
    IsUnit (1 - x) ∧ HasSum (fun k : ℕ ↦ x ^ k) (Ring.inverse (1 - x)) := by
  have hS := hx.hasSum
  have hshift : HasSum (fun k : ℕ ↦ x ^ (k + 1)) (∑' k : ℕ, x ^ k - 1) := by
    simpa only [Finset.sum_range_one, pow_zero] using (hasSum_nat_add_iff' 1).mpr hS
  have hmulL : HasSum (fun k : ℕ ↦ x * x ^ k) (x * ∑' k : ℕ, x ^ k) := hS.mul_left x
  have hmulR : HasSum (fun k : ℕ ↦ x ^ k * x) ((∑' k : ℕ, x ^ k) * x) := hS.mul_right x
  have hleft : (1 - x) * (∑' k : ℕ, x ^ k) = 1 := by
    have heq : x * (∑' k : ℕ, x ^ k) = (∑' k : ℕ, x ^ k) - 1 :=
      hmulL.unique (hshift.congr_fun fun k ↦ (pow_succ' x k).symm)
    rw [sub_mul, one_mul, heq, sub_sub_cancel]
  have hright : (∑' k : ℕ, x ^ k) * (1 - x) = 1 := by
    have heq : (∑' k : ℕ, x ^ k) * x = (∑' k : ℕ, x ^ k) - 1 :=
      hmulR.unique (hshift.congr_fun fun k ↦ (pow_succ x k).symm)
    rw [mul_sub, mul_one, heq, sub_sub_cancel]
  let u : Rˣ := ⟨1 - x, ∑' k : ℕ, x ^ k, hleft, hright⟩
  have hu : IsUnit (1 - x) := ⟨u, rfl⟩
  have hinv : Ring.inverse (1 - x) = ∑' k : ℕ, x ^ k := by
    rw [← show (u : R) = 1 - x from rfl, Ring.inverse_unit]
    rfl
  exact ⟨hu, hinv ▸ hS⟩

private theorem summable_pow_clm_of_gelfandRadius_lt_one {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : gelfandRadius T < 1) :
    Summable (fun k : ℕ ↦ T ^ k) := by
  let r : ℝ := (gelfandRadius T + 1) / 2
  have hr0 : 0 < r := by have h0 := gelfandRadius_nonneg T; dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hgr_lt : gelfandRadius T < r := by dsimp [r]; linarith
  obtain ⟨K, _, hK⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hgr_lt
  have hgeom : Summable (fun k : ℕ ↦ K * r ^ k) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left K
  exact Summable.of_norm_bounded hgeom hK

/-- For a real matrix `A` with `spectralRadius ℂ (A.map Complex.ofRealHom) < 1`, `1 - matrixCLM A`
is a unit and its inverse is given by the Neumann series `\sum_{k=0}^\infty (matrixCLM A)^k`. -/
theorem isUnit_one_sub_matrixCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    IsUnit (1 - matrixCLM A) := by
  have hsum : Summable (fun k : ℕ ↦ matrixCLM A ^ k) :=
    Summable.of_norm_bounded (summable_norm_matrixCLM_pow A hA) (fun _ ↦ le_rfl)
  exact (isUnit_one_sub_and_hasSum_of_summable hsum).1

/-- Neumann series for `matrixCLM A` when `spectralRadius ℂ (A.map Complex.ofRealHom) < 1`. -/
theorem hasSum_pow_matrixCLM_eq_inverse {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    HasSum (fun k : ℕ ↦ matrixCLM A ^ k) (Ring.inverse (1 - matrixCLM A)) := by
  have hsum : Summable (fun k : ℕ ↦ matrixCLM A ^ k) :=
    Summable.of_norm_bounded (summable_norm_matrixCLM_pow A hA) (fun _ ↦ le_rfl)
  exact (isUnit_one_sub_and_hasSum_of_summable hsum).2

private theorem isUnit_and_hasSum_matrix_of_spectralRadius_lt_one {𝕜 : Type*} [RCLike 𝕜]
    {N : ℕ} {B : Matrix (Fin N) (Fin N) 𝕜}
    (hsum : Summable (fun k : ℕ ↦ (Matrix.toEuclideanCLM (𝕜 := 𝕜) B) ^ k)) :
    IsUnit (1 - B) ∧ HasSum (fun k : ℕ ↦ B ^ k) (1 - B)⁻¹ := by
  let e := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := 𝕜)).toAlgEquiv
  have hT := isUnit_one_sub_and_hasSum_of_summable hsum
  have hS : HasSum (fun k : ℕ ↦ B ^ k) (e.symm (Ring.inverse (1 - e B))) := by
    have hcont : Continuous (e.symm :
        (EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) → Matrix (Fin N) (Fin N) 𝕜) :=
      Matrix.continuous_toEuclideanCLM_symm
    have hmap := hT.2.map e.symm.toAddEquiv.toAddMonoidHom hcont
    refine hmap.congr_fun fun k ↦ ?_
    symm
    change e.symm ((Matrix.toEuclideanCLM (𝕜 := 𝕜) B) ^ k) = B ^ k
    rw [← map_pow]
    exact e.symm_apply_apply (B ^ k)
  have hinv_eq : Ring.inverse (1 - B) = e.symm (Ring.inverse (1 - e B)) := by
    obtain ⟨u, hu⟩ := hT.1
    let v : (Matrix (Fin N) (Fin N) 𝕜)ˣ := Units.map e.symm.toMonoidHom u
    have hv : (v : Matrix (Fin N) (Fin N) 𝕜) = 1 - B := by
      change e.symm (u : EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N)) = 1 - B
      rw [hu]
      change e.symm (1 - e B) = 1 - B
      rw [map_sub, map_one, e.symm_apply_apply]
    rw [← hv, Ring.inverse_unit]
    change e.symm (↑u⁻¹ : _) = e.symm (Ring.inverse (1 - e B))
    rw [← Ring.inverse_unit u, hu]
    rfl
  have hu : IsUnit (1 - B) := by
    obtain ⟨u, hu⟩ := hT.1
    refine ⟨Units.map e.symm.toMonoidHom u, ?_⟩
    change e.symm (u : _) = 1 - B
    rw [hu]
    change e.symm (1 - e B) = 1 - B
    rw [map_sub, map_one, e.symm_apply_apply]
  have hdet : IsUnit (1 - B).det := (Matrix.isUnit_iff_isUnit_det (1 - B)).mp hu
  have hinv_mat : Ring.inverse (1 - B) = (1 - B)⁻¹ := by
    rw [← hinv_eq] at hS
    have hmul : (1 - B) * Ring.inverse (1 - B) = 1 := Ring.mul_inverse_cancel _ hu
    calc Ring.inverse (1 - B)
        = (1 - B)⁻¹ * ((1 - B) * Ring.inverse (1 - B)) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (1 - B)⁻¹ := by rw [hmul, Matrix.mul_one]
  rw [← hinv_eq, hinv_mat] at hS
  exact ⟨hu, hS⟩

private theorem isUnit_and_hasSum_complex_of_spectralRadius_lt_one {N : ℕ}
    (B : Matrix (Fin N) (Fin N) ℂ) (hB : spectralRadius ℂ B < 1) :
    IsUnit (1 - B) ∧ HasSum (fun k : ℕ ↦ B ^ k) (1 - B)⁻¹ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) B
  have hsp : spectrum ℂ T = spectrum ℂ B :=
    AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toAlgEquiv B
  have hrad : spectralRadius ℂ T < 1 := by
    simpa only [spectralRadius_eq_of_unital, hsp] using hB
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hrad
  have hsum := summable_pow_clm_of_gelfandRadius_lt_one (T := T) (ENNReal.ofReal_lt_one.mp hrad)
  exact isUnit_and_hasSum_matrix_of_spectralRadius_lt_one hsum

/-- For a complex square matrix `B` with `spectralRadius ℂ B < 1`, `1 - B` is invertible. -/
theorem isUnit_one_sub_complex {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (hB : spectralRadius ℂ B < 1) :
    IsUnit (1 - B) :=
  (isUnit_and_hasSum_complex_of_spectralRadius_lt_one B hB).1

/-- Neumann series `(1 - B)⁻¹ = \sum_{k=0}^\infty B^k` for a complex matrix `B` with
`spectralRadius ℂ B < 1`. -/
theorem hasSum_pow_eq_inv_one_sub_complex {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (hB : spectralRadius ℂ B < 1) :
    HasSum (fun k : ℕ ↦ B ^ k) (1 - B)⁻¹ :=
  (isUnit_and_hasSum_complex_of_spectralRadius_lt_one B hB).2

/-- For a real square matrix `A` with `spectralRadius ℂ (A.map Complex.ofRealHom) < 1`, `1 - A`
is invertible. -/
theorem isUnit_one_sub_of_spectralRadius_lt_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    IsUnit (1 - A) := by
  have hsum : Summable (fun k : ℕ ↦ matrixCLM A ^ k) :=
    Summable.of_norm_bounded (summable_norm_matrixCLM_pow A hA) (fun _ ↦ le_rfl)
  exact (isUnit_and_hasSum_matrix_of_spectralRadius_lt_one hsum).1

/-- Neumann series `(1 - A)⁻¹ = \sum_{k=0}^\infty A^k` for a real matrix `A` with
`spectralRadius ℂ (A.map Complex.ofRealHom) < 1`. -/
theorem hasSum_pow_eq_inv_one_sub {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    HasSum (fun k : ℕ ↦ A ^ k) (1 - A)⁻¹ := by
  have hsum : Summable (fun k : ℕ ↦ matrixCLM A ^ k) :=
    Summable.of_norm_bounded (summable_norm_matrixCLM_pow A hA) (fun _ ↦ le_rfl)
  exact (isUnit_and_hasSum_matrix_of_spectralRadius_lt_one hsum).2

/-- Periodic-point spectral lemma (`RC21.tex:350-356`): if `\rho(A) < 1`, `n_{min} \le n`,
`\|\lambda_j\| \le \|\lambda_{max}\|`, and `\rho(\lambda_{max} A^{n_{min}}) < 1`, then
`\rho(\lambda_j A^n) < 1`, `I - \lambda_j A^n` is invertible, and
`(I - \lambda_j A^n)⁻¹ = \sum_{k=0}^\infty \lambda_j^k A^{nk}`. -/
theorem spectralRadius_smul_pow_lt_one_of_min {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    {n_min n : ℕ} (hn : n_min ≤ n) {lam_j lam_max : ℂ} (hlam : ‖lam_j‖ ≤ ‖lam_max‖)
    (hmax : spectralRadius ℂ (lam_max • (A.map Complex.ofRealHom) ^ n_min) < 1) :
    spectralRadius ℂ (lam_j • (A.map Complex.ofRealHom) ^ n) < 1 ∧
      IsUnit (1 - lam_j • (A.map Complex.ofRealHom) ^ n) ∧
      HasSum (fun k : ℕ ↦ lam_j ^ k • (A.map Complex.ofRealHom) ^ (n * k))
        (1 - lam_j • (A.map Complex.ofRealHom) ^ n)⁻¹ := by
  let Aℂ : Matrix (Fin N) (Fin N) ℂ := A.map Complex.ofRealHom
  have hspec_lt : spectralRadius ℂ (lam_j • Aℂ ^ n) < 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have : Subsingleton (Matrix (Fin 0) (Fin 0) ℂ) := inferInstance
      simp [spectralRadius]
    · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      let T := Matrix.toEuclideanCLM (𝕜 := ℂ) Aℂ
      have hsp_eq (B : Matrix (Fin N) (Fin N) ℂ) :
          spectralRadius ℂ B =
            ENNReal.ofReal (gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℂ) B)) := by
        have hsp : spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) B) = spectrum ℂ B :=
          AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toAlgEquiv B
        rw [← spectrum.spectralRadius_eq_gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℂ) B)]
        simp only [spectralRadius_eq_of_unital, hsp]
      have hρA : gelfandRadius T < 1 := by
        have hA' := hA
        rw [hsp_eq Aℂ] at hA'
        exact ENNReal.ofReal_lt_one.mp hA'
      have hρmax : ‖lam_max‖ * gelfandRadius T ^ n_min < 1 := by
        have hmax' := hmax
        rw [hsp_eq, map_smul, map_pow, gelfandRadius_smul, gelfandRadius_pow] at hmax'
        exact ENNReal.ofReal_lt_one.mp hmax'
      have hρj : gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℂ) (lam_j • Aℂ ^ n)) < 1 := by
        rw [map_smul, map_pow, gelfandRadius_smul, gelfandRadius_pow]
        have hpow_le : gelfandRadius T ^ n ≤ gelfandRadius T ^ n_min := by
          have hsub : n = n_min + (n - n_min) := (Nat.add_sub_of_le hn).symm
          rw [hsub, pow_add]
          have hle1 : gelfandRadius T ^ (n - n_min) ≤ 1 :=
            pow_le_one₀ (gelfandRadius_nonneg T) hρA.le
          exact mul_le_of_le_one_right (pow_nonneg (gelfandRadius_nonneg T) n_min) hle1
        calc ‖lam_j‖ * gelfandRadius T ^ n
            ≤ ‖lam_max‖ * gelfandRadius T ^ n_min :=
              mul_le_mul hlam hpow_le (pow_nonneg (gelfandRadius_nonneg T) n) (norm_nonneg lam_max)
          _ < 1 := hρmax
      rw [hsp_eq]
      exact ENNReal.ofReal_lt_one.mpr hρj
  have hunit := isUnit_one_sub_complex (lam_j • Aℂ ^ n) hspec_lt
  have hsum := hasSum_pow_eq_inv_one_sub_complex (lam_j • Aℂ ^ n) hspec_lt
  have hpow_eq : (fun k : ℕ ↦ (lam_j • Aℂ ^ n) ^ k) = fun k : ℕ ↦ lam_j ^ k • Aℂ ^ (n * k) := by
    ext k i j
    simp [smul_pow, pow_mul]
  rw [hpow_eq] at hsum
  exact ⟨hspec_lt, hunit, hsum⟩


/-- Passing to a positive power `A^ℓ` (`1 ≤ ℓ`) preserves `ρ(A) < 1`. -/
theorem spectralRadius_pow_lt_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    spectralRadius ℂ ((A ^ ℓ).map Complex.ofRealHom) < 1 := by
  rw [Matrix.map_pow]
  have h := (spectralRadius_smul_pow_lt_one_of_min A hA (n_min := 1) hℓ
    (lam_j := 1) (lam_max := 1) le_rfl (by simpa using hA)).1
  simpa using h

/-- For a real matrix `A` with `ρ(A) < 1` and `1 ≤ ℓ`, `1 - A^ℓ` is invertible and
`(1 - A^ℓ)⁻¹ = ∑_{t=0}^∞ (A^ℓ)^t`. -/
theorem isUnit_one_sub_pow_of_spectralRadius_lt_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsUnit (1 - A ^ ℓ) ∧ HasSum (fun t : ℕ ↦ (A ^ ℓ) ^ t) (1 - A ^ ℓ)⁻¹ :=
  ⟨isUnit_one_sub_of_spectralRadius_lt_one (A ^ ℓ) (spectralRadius_pow_lt_one A hA hℓ),
    hasSum_pow_eq_inv_one_sub (A ^ ℓ) (spectralRadius_pow_lt_one A hA hℓ)⟩

/-- Operator-level invertibility and Neumann series for `1 - (matrixCLM A)^ℓ` when `ρ(A) < 1`
and `1 ≤ ℓ`. -/
theorem isUnit_one_sub_matrixCLM_pow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsUnit (1 - matrixCLM A ^ ℓ) ∧
      HasSum (fun t : ℕ ↦ (matrixCLM A ^ ℓ) ^ t) (Ring.inverse (1 - matrixCLM A ^ ℓ)) := by
  have hpow : matrixCLM A ^ ℓ = matrixCLM (A ^ ℓ) := (matrixCLM_pow A ℓ).symm
  rw [hpow]
  have hρ := spectralRadius_pow_lt_one A hA hℓ
  exact ⟨isUnit_one_sub_matrixCLM (A ^ ℓ) hρ, hasSum_pow_matrixCLM_eq_inverse (A ^ ℓ) hρ⟩

/-- Decomposing `j = (j / k) * k + (j % k)` (`0 < k`) bounds `‖matrixCLM A ^ j‖` by
`‖matrixCLM A ^ k‖ ^ (j / k) * K`, where `K = max_{0 ≤ s < k} ‖matrixCLM A ^ s‖`. -/
theorem norm_matrixCLM_pow_le_block {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {k : ℕ}
    (hk : 0 < k) :
    let K : ℝ := (Finset.range k).sup' ⟨0, Finset.mem_range.mpr hk⟩
      fun s ↦ ‖matrixCLM A ^ s‖
    0 ≤ K ∧ ∀ j : ℕ, ‖matrixCLM A ^ j‖ ≤ ‖matrixCLM A ^ k‖ ^ (j / k) * K := by
  intro K
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun s ↦ ‖matrixCLM A ^ s‖) (Finset.mem_range.mpr hk))
  refine ⟨hK0, fun j ↦ ?_⟩
  have hdiv : j = k * (j / k) + j % k := (Nat.div_add_mod j k).symm
  have hmod : j % k ∈ Finset.range k := Finset.mem_range.mpr (Nat.mod_lt j hk)
  have hrem : ‖matrixCLM A ^ (j % k)‖ ≤ K := Finset.le_sup' (fun s ↦ ‖matrixCLM A ^ s‖) hmod
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  calc ‖(matrixCLM A ^ k) ^ (j / k) * matrixCLM A ^ (j % k)‖
      ≤ ‖(matrixCLM A ^ k) ^ (j / k)‖ * ‖matrixCLM A ^ (j % k)‖ := norm_mul_le _ _
    _ ≤ ‖matrixCLM A ^ k‖ ^ (j / k) * K := by
        have hpow_le : ‖(matrixCLM A ^ k) ^ (j / k)‖ ≤ ‖matrixCLM A ^ k‖ ^ (j / k) := by
          rcases Nat.eq_zero_or_pos (j / k) with h0 | hpos
          · rw [h0, pow_zero, pow_zero]
            exact ContinuousLinearMap.norm_id_le
          · exact norm_pow_le' _ hpos
        exact mul_le_mul hpow_le hrem (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

end SpectralRadius

end Papers.arxiv_2108_05024
