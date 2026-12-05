module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "A four-mean
   theorem and its application to pseudospectra", arXiv:2109.14472,
   https://arxiv.org/abs/2109.14472. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2109_14472.Sharpness

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Polynomial Frobenius Identity and Matrix Similarity from Super-Identical Pseudospectra

This module establishes the two foundational matrix results cited in Section 4 of Thomas Ransford
and Nathan Walsh, *"A four-mean theorem and its application to pseudospectra"* (`arXiv:2109.14472`):

1. **Fortier Bourque–Ransford polynomial Frobenius identity (`[FR09]`, pp. 516–517)**: if two
   $N \times N$ complex matrices `A` and `B` have super-identical pseudospectra, then for every
   polynomial `p`, $\sum_{j=0}^{N-1} s_j(p(A))^2 = \sum_{j=0}^{N-1} s_j(p(B))^2$.
   This is proved without contour integration by expanding
   $\mathrm{tr}(((I - r w A)^{-1})^* (I - r w A)^{-1})$ as a real-analytic power series in $r$
   for $|r| < (\max\{\|A\|, \|B\|\} + 1)^{-1}$ and $w = e^{i\theta}$, extracting the homogeneous
   degree-$n$ trigonometric polynomials in $w$, and matching all mixed trace moments
   $\mathrm{tr}((A^*)^j A^k) = \mathrm{tr}((B^*)^j B^k)$.
2. **Armentia–Gracia–Velasco similarity theorem (`[AGV12]`)**: any two $N \times N$ complex
   matrices `A` and `B` with super-identical pseudospectra are similar (`Matrix.IsSimilar A B`).
   Passing to Jordan normal forms $J_1, J_2$, similarity of $A \sim J_1$ and $B \sim J_2$ yields
   uniform multiplicative comparability of all singular values of $J_1 - zI$ and $J_2 - zI$, while
   analyzing the block-diagonal Gram characteristic polynomial at $z = \nu - \varepsilon$ separates
   each Jordan block of size $m$ at eigenvalue $\nu$ via an $\varepsilon^m$ smallest singular value
   versus $\ge 1/2$ on the remaining $m - 1$ singular values.

## Main declarations

- `Papers.arxiv_2109_14472.HasSuperIdenticalPseudospectra.sum_sq_singularValues_aeval`: equality
  of $\sum_{j=0}^{N-1} s_j(p(A))^2$ and $\sum_{j=0}^{N-1} s_j(p(B))^2$ for every `p : Polynomial ℂ`.
- `Papers.arxiv_2109_14472.HasSuperIdenticalPseudospectra.isSimilar`: similarity
  `Matrix.IsSimilar A B` whenever `HasSuperIdenticalPseudospectra A B`.

## Source correspondence

Corresponds to the cited matrix results in `paper_v6.tex`:
- Section `` (``, Armentia–Gracia–Velasco `[AGV12]`):
  `HasSuperIdenticalPseudospectra.isSimilar`.
- Section ``, proof of `` (``, Fortier
  Bourque–Ransford `[FR09]` pp. 516–517; `` via `[AGV12]`):
  `HasSuperIdenticalPseudospectra.sum_sq_singularValues_aeval` and
  `HasSuperIdenticalPseudospectra.isSimilar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_14472

open scoped BigOperators Matrix Matrix.Norms.L2Operator Polynomial Topology

/-! ### Part 1: Fortier Bourque–Ransford polynomial Frobenius identity -/

section PolynomialFrobenius

private lemma sum_sq_singularValues_eq_trace_conjTranspose_mul {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) :
    ((∑ j : Fin N, (Matrix.toEuclideanLin M).singularValues j ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
  let T := Matrix.toEuclideanLin M
  have htrace_lin : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin N)) (T.adjoint ∘ₗ T) =
      (Mᴴ * M).trace := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hmul : Matrix.toEuclideanLin Mᴴ ∘ₗ Matrix.toEuclideanLin M =
        Matrix.toEuclideanLin (Mᴴ * M) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hmul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  have hsum_sv : T.singularValues.sum (fun _ s ↦ s ^ 2) =
      ∑ j : Fin N, T.singularValues j ^ 2 := by
    rw [← T.sum_fin_singularValues (· ^ 2) (by simp)]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ T.singularValues k ^ 2)
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin N)))]
    rw [finrank_euclideanSpace_fin, ← Fin.sum_univ_eq_sum_range (fun k ↦ T.singularValues k ^ 2) N]
  have htr : ((T.singularValues.sum (fun _ s ↦ s ^ 2) : ℝ) : ℂ) = (Mᴴ * M).trace :=
    (LinearMap.trace_adjoint_comp_self_eq_sum_sq_singularValues T).symm.trans htrace_lin
  change ((∑ j : Fin N, T.singularValues j ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace
  rw [← hsum_sv]
  exact htr

private lemma trace_conjTranspose_aeval_mul_aeval {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (p : Polynomial ℂ) :
    ((Polynomial.aeval M p)ᴴ * Polynomial.aeval M p).trace =
      ∑ j ∈ Finset.range (p.natDegree + 1), ∑ k ∈ Finset.range (p.natDegree + 1),
        (star (p.coeff j) * p.coeff k) * (Mᴴ ^ j * M ^ k).trace := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree)]
  have hconj :
      (∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • M ^ j)ᴴ =
        ∑ j ∈ Finset.range (p.natDegree + 1), star (p.coeff j) • Mᴴ ^ j := by
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow]
  rw [hconj, Finset.sum_mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]

private lemma singularValues_one_sub_smul_eq {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : HasSuperIdenticalPseudospectra A B) (z : ℂ) :
    (Matrix.toEuclideanLin (1 - z • A)).singularValues =
      (Matrix.toEuclideanLin (1 - z • B)).singularValues := by
  by_cases hz : z = 0
  · simp [hz]
  · have hfac (M : Matrix (Fin N) (Fin N) ℂ) : 1 - z • M = (-z) • (M - z⁻¹ • 1) := by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hz, neg_one_smul, sub_neg_eq_add,
        neg_smul, add_comm, ← sub_eq_add_neg]
    rw [hfac A, hfac B, map_smul, map_smul, LinearMap.singularValues_smul,
      LinearMap.singularValues_smul]
    congr 1
    exact (hasSuperIdenticalPseudospectra_iff_singularValues_eq A B).mp h z⁻¹

private lemma l2OpNorm_one_of_pos {N : ℕ} (hN : 0 < N) :
    ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
  simpa using norm_le_pi_norm (fun _ : Fin N ↦ (1 : ℂ)) ⟨0, hN⟩

private lemma norm_trace_le_mul_l2OpNorm {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖X.trace‖ ≤ (N : ℝ) * ‖X‖ := by
  have hdiag (i : Fin N) : ‖X i i‖ ≤ ‖X‖ := by
    let e : EuclideanSpace ℂ (Fin N) := EuclideanSpace.basisFun (Fin N) ℂ i
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin N) ℂ).orthonormal.norm_eq_one i
    have hmul : (Matrix.toEuclideanLin X e) i = X i i := by
      simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
    have hnorm := Matrix.l2_opNorm_mulVec X e
    have hcomp : ‖((EuclideanSpace.equiv (Fin N) ℂ).symm (X *ᵥ e)) i‖ ≤
        ‖(EuclideanSpace.equiv (Fin N) ℂ).symm (X *ᵥ e)‖ :=
      PiLp.norm_apply_le _ i
    have hcomp' : ‖(X *ᵥ e) i‖ ≤ ‖X‖ * ‖e‖ := by
      refine hcomp.trans ?_
      simpa using hnorm
    have hxy : (X *ᵥ e) i = X i i := hmul
    rw [hxy, he, mul_one] at hcomp'
    exact hcomp'
  calc
    ‖X.trace‖ = ‖∑ i : Fin N, X i i‖ := rfl
    _ ≤ ∑ i : Fin N, ‖X i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖X‖ := Finset.sum_le_sum fun i _ ↦ hdiag i
    _ = (N : ℝ) * ‖X‖ := by simp

private lemma l2OpNorm_pow_le {N : ℕ} (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    ‖M ^ n‖ ≤ ‖M‖ ^ n := by
  induction n with
  | zero => simp [l2OpNorm_one_of_pos hN]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le (M ^ n) M).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg M))

private lemma trace_inv_one_sub_smul_eq {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (h : HasSuperIdenticalPseudospectra A B)
    {z : ℂ} (hz : ‖z‖ < (max ‖A‖ ‖B‖ + 1)⁻¹) :
    (((1 - z • A)⁻¹)ᴴ * (1 - z • A)⁻¹).trace =
      (((1 - z • B)⁻¹)ᴴ * (1 - z • B)⁻¹).trace := by
  have hnorm_lt (M : Matrix (Fin N) (Fin N) ℂ) (hM : ‖M‖ ≤ max ‖A‖ ‖B‖) :
      ‖z • M‖ < 1 := by
    rw [norm_smul]
    have hden : 0 < max ‖A‖ ‖B‖ + 1 := by positivity
    calc
      ‖z‖ * ‖M‖ ≤ ‖z‖ * max ‖A‖ ‖B‖ := mul_le_mul_of_nonneg_left hM (norm_nonneg z)
      _ ≤ ‖z‖ * (max ‖A‖ ‖B‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)
      _ < (max ‖A‖ ‖B‖ + 1)⁻¹ * (max ‖A‖ ‖B‖ + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ hden.ne'
  let uA : GL (Fin N) ℂ := Units.oneSub (z • A) (hnorm_lt A (le_max_left _ _))
  let uB : GL (Fin N) ℂ := Units.oneSub (z • B) (hnorm_lt B (le_max_right _ _))
  have huA : (uA : Matrix (Fin N) (Fin N) ℂ) = 1 - z • A := rfl
  have huB : (uB : Matrix (Fin N) (Fin N) ℂ) = 1 - z • B := rfl
  have hinvA : ((uA⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = (1 - z • A)⁻¹ := by
    rw [Matrix.coe_units_inv, huA]
  have hinvB : ((uB⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = (1 - z • B)⁻¹ := by
    rw [Matrix.coe_units_inv, huB]
  have hsv_inv : ∀ j : Fin N,
      (Matrix.toEuclideanLin (1 - z • A)⁻¹).singularValues j =
        (Matrix.toEuclideanLin (1 - z • B)⁻¹).singularValues j := by
    intro j
    rw [← hinvA, ← hinvB, Matrix.singularValues_inv uA j, Matrix.singularValues_inv uB j]
    have h1 := congrArg (fun f : ℕ →₀ ℝ ↦ f j.rev) (singularValues_one_sub_smul_eq h z)
    rw [huA, huB, h1]
  have hsum_sq :
      ((∑ j : Fin N, (Matrix.toEuclideanLin (1 - z • A)⁻¹).singularValues j ^ 2 : ℝ) : ℂ) =
        ((∑ j : Fin N, (Matrix.toEuclideanLin (1 - z • B)⁻¹).singularValues j ^ 2 : ℝ) : ℂ) := by
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsv_inv j]
  rwa [sum_sq_singularValues_eq_trace_conjTranspose_mul,
    sum_sq_singularValues_eq_trace_conjTranspose_mul] at hsum_sq

private lemma trace_inv_one_sub_smul_hasSum {N : ℕ} (hN : 0 < N)
    (M : Matrix (Fin N) (Fin N) ℂ) (w : ℂ) (hw : ‖w‖ = 1) (r : ℝ)
    (hr : ‖r‖ * ‖M‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (r : ℂ) ^ n * ∑ jk ∈ Finset.antidiagonal n,
        star w ^ jk.1 * w ^ jk.2 * (Mᴴ ^ jk.1 * M ^ jk.2).trace)
      (((1 - ((r : ℂ) * w) • M)⁻¹)ᴴ * (1 - ((r : ℂ) * w) • M)⁻¹).trace := by
  let z : ℂ := (r : ℂ) * w
  have hzM : ‖z • M‖ < 1 := by
    simpa [z, norm_smul, hw] using hr
  have hinv_eq : (1 - z • M)⁻¹ = ∑' k : ℕ, (z • M) ^ k :=
    Matrix.inv_eq_right_inv (mul_neg_geom_series (z • M) hzM)
  have hsum_g : Summable (fun k : ℕ ↦ ‖(z • M) ^ k‖) := by
    have hgeom : Summable (fun k : ℕ ↦ (‖r‖ * ‖M‖) ^ k) :=
      summable_geometric_of_lt_one (by positivity) hr
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    refine (l2OpNorm_pow_le hN (z • M) k).trans ?_
    simp [z, norm_smul, hw]
  have hsum_f : Summable (fun j : ℕ ↦ ‖((z • M) ^ j)ᴴ‖) := by
    simpa only [Matrix.l2_opNorm_conjTranspose] using hsum_g
  have hinv_conj : ((1 - z • M)⁻¹)ᴴ = ∑' j : ℕ, ((z • M) ^ j)ᴴ := by
    rw [hinv_eq]
    have hcont : Continuous (Matrix.conjTranspose :
        Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) := by
      refine Isometry.continuous ?_
      rw [isometry_iff_dist_eq]
      intro X Y
      rw [dist_eq_norm, dist_eq_norm, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    have htend : HasSum (fun j : ℕ ↦ ((z • M) ^ j)ᴴ) (∑' j : ℕ, (z • M) ^ j)ᴴ := by
      have ht := (hcont.tendsto _).comp hsum_g.of_norm.hasSum
      exact ht.congr fun s ↦ by simp only [Function.comp_apply, Matrix.conjTranspose_sum]
    exact htend.tsum_eq.symm
  have hprod :
      ((1 - z • M)⁻¹)ᴴ * (1 - z • M)⁻¹ =
        ∑' n : ℕ, ∑ jk ∈ Finset.antidiagonal n, ((z • M) ^ jk.1)ᴴ * (z • M) ^ jk.2 := by
    rw [hinv_conj, hinv_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_f hsum_g
  have hsum_prod : Summable (fun n : ℕ ↦
      ∑ jk ∈ Finset.antidiagonal n, ((z • M) ^ jk.1)ᴴ * (z • M) ^ jk.2) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hsum_f hsum_g).of_norm
  have htr_cont : Continuous (Matrix.trace : Matrix (Fin N) (Fin N) ℂ → ℂ) :=
    (Matrix.traceLinearMap (Fin N) ℂ ℂ).continuous_of_finiteDimensional
  have hhas_tr :
      HasSum (fun n : ℕ ↦
          (∑ jk ∈ Finset.antidiagonal n, ((z • M) ^ jk.1)ᴴ * (z • M) ^ jk.2).trace)
        (((1 - z • M)⁻¹)ᴴ * (1 - z • M)⁻¹).trace := by
    rw [hprod]
    have ht := (htr_cont.tendsto _).comp hsum_prod.hasSum
    exact ht.congr fun s ↦ by
      simp only [Function.comp_apply, Matrix.trace_sum]
  refine hhas_tr.congr_fun fun n ↦ ?_
  rw [Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jk hjk ↦ ?_
  have hjk_eq : jk.1 + jk.2 = n := Finset.mem_antidiagonal.mp hjk
  rw [smul_pow, smul_pow, Matrix.conjTranspose_smul, Matrix.conjTranspose_pow,
    smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  have hstar_r : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  have hcoef : star z ^ jk.1 * z ^ jk.2 = (r : ℂ) ^ n * (star w ^ jk.1 * w ^ jk.2) := by
    simp only [z, star_mul', hstar_r, mul_pow, ← hjk_eq, pow_add]
    ring
  rw [star_pow, hcoef]
  ring

private lemma trace_conjTranspose_pow_mul_pow_eq {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (h : HasSuperIdenticalPseudospectra A B)
    (j k : ℕ) : (Aᴴ ^ j * A ^ k).trace = (Bᴴ ^ j * B ^ k).trace := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Matrix.trace]
  let R : ℝ := (max ‖A‖ ‖B‖ + 1)⁻¹
  have hR : 0 < R := by positivity
  have hcoeff_zero : ∀ (w : ℂ), ‖w‖ = 1 → ∀ n : ℕ,
      ∑ jk ∈ Finset.antidiagonal n,
        star w ^ jk.1 * w ^ jk.2 * ((Aᴴ ^ jk.1 * A ^ jk.2).trace - (Bᴴ ^ jk.1 * B ^ jk.2).trace) =
      0 := by
    intro w hw n
    let c : ℕ → ℂ := fun m ↦ ∑ jk ∈ Finset.antidiagonal m,
      star w ^ jk.1 * w ^ jk.2 * ((Aᴴ ^ jk.1 * A ^ jk.2).trace - (Bᴴ ^ jk.1 * B ^ jk.2).trace)
    let p : FormalMultilinearSeries ℝ ℝ ℂ :=
      fun m ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (c m)
    let r₀ : NNReal := ⟨R / 2, by positivity⟩
    have hr₀_pos : 0 < r₀ := NNReal.coe_pos.mp (show (0 : ℝ) < R / 2 by positivity)
    have hr₀_lt : (r₀ : ℝ) < R := half_lt_self hR
    have hnorm_c : ∀ m : ℕ, ‖c m‖ ≤ (m + 1 : ℝ) * (2 * (N : ℝ) * (max ‖A‖ ‖B‖) ^ m) := by
      intro m
      have hterm : ∀ jk ∈ Finset.antidiagonal m,
          ‖star w ^ jk.1 * w ^ jk.2 *
            ((Aᴴ ^ jk.1 * A ^ jk.2).trace - (Bᴴ ^ jk.1 * B ^ jk.2).trace)‖ ≤
            2 * (N : ℝ) * (max ‖A‖ ‖B‖) ^ m := by
        intro jk hjk
        have hjk_eq : jk.1 + jk.2 = m := Finset.mem_antidiagonal.mp hjk
        have hsw : ‖star w ^ jk.1 * w ^ jk.2‖ = 1 := by
          rw [norm_mul, norm_pow, norm_pow, norm_star, hw, one_pow, one_pow, mul_one]
        rw [norm_mul, hsw, one_mul]
        have hM (M : Matrix (Fin N) (Fin N) ℂ) (hM : ‖M‖ ≤ max ‖A‖ ‖B‖) :
            ‖(Mᴴ ^ jk.1 * M ^ jk.2).trace‖ ≤ (N : ℝ) * (max ‖A‖ ‖B‖) ^ m := by
          refine (norm_trace_le_mul_l2OpNorm _).trans ?_
          gcongr
          calc
            ‖Mᴴ ^ jk.1 * M ^ jk.2‖ ≤ ‖Mᴴ ^ jk.1‖ * ‖M ^ jk.2‖ := norm_mul_le _ _
            _ ≤ ‖Mᴴ‖ ^ jk.1 * ‖M‖ ^ jk.2 :=
              mul_le_mul (l2OpNorm_pow_le hN Mᴴ jk.1) (l2OpNorm_pow_le hN M jk.2)
                (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
            _ = ‖M‖ ^ jk.1 * ‖M‖ ^ jk.2 := by rw [Matrix.l2_opNorm_conjTranspose]
            _ = ‖M‖ ^ m := by rw [← pow_add, hjk_eq]
            _ ≤ (max ‖A‖ ‖B‖) ^ m := pow_le_pow_left₀ (norm_nonneg M) hM m
        calc
          ‖(Aᴴ ^ jk.1 * A ^ jk.2).trace - (Bᴴ ^ jk.1 * B ^ jk.2).trace‖ ≤
              ‖(Aᴴ ^ jk.1 * A ^ jk.2).trace‖ + ‖(Bᴴ ^ jk.1 * B ^ jk.2).trace‖ := norm_sub_le _ _
          _ ≤ (N : ℝ) * (max ‖A‖ ‖B‖) ^ m + (N : ℝ) * (max ‖A‖ ‖B‖) ^ m :=
            add_le_add (hM A (le_max_left _ _)) (hM B (le_max_right _ _))
          _ = 2 * (N : ℝ) * (max ‖A‖ ‖B‖) ^ m := by ring
      calc
        ‖c m‖ ≤ ∑ jk ∈ Finset.antidiagonal m,
            ‖star w ^ jk.1 * w ^ jk.2 *
              ((Aᴴ ^ jk.1 * A ^ jk.2).trace - (Bᴴ ^ jk.1 * B ^ jk.2).trace)‖ := norm_sum_le _ _
        _ ≤ ∑ _jk ∈ Finset.antidiagonal m, 2 * (N : ℝ) * (max ‖A‖ ‖B‖) ^ m :=
          Finset.sum_le_sum hterm
        _ = (m + 1 : ℝ) * (2 * (N : ℝ) * (max ‖A‖ ‖B‖) ^ m) := by
          simp [Finset.Nat.card_antidiagonal]
    have hbound : ∃ C : ℝ, ∀ m : ℕ, ‖p m‖ * (r₀ : ℝ) ^ m ≤ C := by
      have hpow_le : ∀ m : ℕ, (m + 1 : ℝ) * ((1 / 2 : ℝ) ^ m) ≤ 2 := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
          have hm : (m + 2 : ℝ) ≤ 2 * (m + 1 : ℝ) := by linarith
          calc
            ((m + 1 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) =
                (m + 2 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
              push_cast; ring
            _ ≤ (2 * (m + 1 : ℝ)) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by gcongr
            _ = (m + 1 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
            _ ≤ 2 := ih
      refine ⟨4 * (N : ℝ), fun m ↦ ?_⟩
      have hrM : max ‖A‖ ‖B‖ * (r₀ : ℝ) ≤ 1 / 2 := by
        have hlt : max ‖A‖ ‖B‖ * R ≤ 1 := by
          have hpos : 0 < max ‖A‖ ‖B‖ + 1 := by positivity
          calc
            max ‖A‖ ‖B‖ * R ≤ (max ‖A‖ ‖B‖ + 1) * R := by gcongr; linarith
            _ = 1 := mul_inv_cancel₀ hpos.ne'
        change max ‖A‖ ‖B‖ * (R / 2) ≤ 1 / 2
        linarith
      calc
        ‖p m‖ * (r₀ : ℝ) ^ m = ‖c m‖ * (r₀ : ℝ) ^ m := by
          rw [ContinuousMultilinearMap.norm_mkPiRing]
        _ ≤ (m + 1 : ℝ) * (2 * (N : ℝ) * (max ‖A‖ ‖B‖) ^ m) * (r₀ : ℝ) ^ m := by
          gcongr; exact hnorm_c m
        _ = 2 * (N : ℝ) * ((m + 1 : ℝ) * (max ‖A‖ ‖B‖ * (r₀ : ℝ)) ^ m) := by
          rw [mul_pow]; ring
        _ ≤ 2 * (N : ℝ) * ((m + 1 : ℝ) * (1 / 2 : ℝ) ^ m) := by gcongr
        _ ≤ 2 * (N : ℝ) * 2 := by gcongr; exact hpow_le m
        _ = 4 * (N : ℝ) := by ring
    obtain ⟨C, hC⟩ := hbound
    have hrad : (r₀ : ENNReal) ≤ p.radius := p.le_radius_of_bound C hC
    have hfps : HasFPowerSeriesOnBall (0 : ℝ → ℂ) p 0 r₀ := by
      refine ⟨hrad, ENNReal.coe_pos.mpr hr₀_pos, fun {r} hr ↦ ?_⟩
      have hr_lt : ‖r‖ < R := by
        have hr' : ‖r‖ < (r₀ : ℝ) := by
          rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at hr
          exact NNReal.coe_lt_coe.mpr hr
        exact hr'.trans hr₀_lt
      have hr_mul (M : Matrix (Fin N) (Fin N) ℂ) (hM : ‖M‖ ≤ max ‖A‖ ‖B‖) :
          ‖r‖ * ‖M‖ < 1 := by
        have hden : 0 < max ‖A‖ ‖B‖ + 1 := by positivity
        calc
          ‖r‖ * ‖M‖ ≤ ‖r‖ * max ‖A‖ ‖B‖ := mul_le_mul_of_nonneg_left hM (norm_nonneg r)
          _ ≤ ‖r‖ * (max ‖A‖ ‖B‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg r)
          _ < R * (max ‖A‖ ‖B‖ + 1) := by gcongr
          _ = 1 := inv_mul_cancel₀ hden.ne'
      have hA := trace_inv_one_sub_smul_hasSum hN A w hw r (hr_mul A (le_max_left _ _))
      have hB := trace_inv_one_sub_smul_hasSum hN B w hw r (hr_mul B (le_max_right _ _))
      have heq_tr := trace_inv_one_sub_smul_eq h (z := (r : ℂ) * w) (by
        simpa [norm_mul, hw] using hr_lt)
      have hsub := hA.sub hB
      rw [heq_tr, sub_self] at hsub
      refine hsub.congr_fun fun m ↦ ?_
      dsimp only [p]
      rw [ContinuousMultilinearMap.mkPiRing_apply]
      have hprod_r : (∏ _i : Fin m, r) = r ^ m := by simp
      rw [hprod_r, Complex.real_smul, Complex.ofReal_pow, ← mul_sub]
      dsimp only [c]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun jk _ ↦ ?_
      ring
    have hp0 : p = 0 := hfps.hasFPowerSeriesAt.eq_zero
    have hp_one : p n (fun _ ↦ (1 : ℝ)) = 0 := by rw [hp0]; rfl
    simpa [p, ContinuousMultilinearMap.mkPiRing_apply, c] using hp_one
  let n : ℕ := j + k
  let P : Polynomial ℂ := ∑ xy ∈ Finset.antidiagonal n,
    Polynomial.C ((Aᴴ ^ xy.1 * A ^ xy.2).trace - (Bᴴ ^ xy.1 * B ^ xy.2).trace) *
      Polynomial.X ^ (2 * xy.2)
  have hP_root : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, P.IsRoot (Complex.exp (θ * Complex.I)) := by
    intro θ _
    let w : ℂ := Complex.exp (θ * Complex.I)
    have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hws : w * star w = 1 := by
      change w * starRingEnd ℂ w = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one]
    have h0 := hcoeff_zero w hw n
    have hmul0 : w ^ n * (∑ xy ∈ Finset.antidiagonal n,
        star w ^ xy.1 * w ^ xy.2 *
          ((Aᴴ ^ xy.1 * A ^ xy.2).trace - (Bᴴ ^ xy.1 * B ^ xy.2).trace)) = 0 := by
      rw [h0, mul_zero]
    rw [Finset.mul_sum] at hmul0
    rw [Polynomial.IsRoot.def]
    change Polynomial.evalRingHom w P = 0
    rw [map_sum, ← hmul0]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hxy_eq : xy.1 + xy.2 = n := Finset.mem_antidiagonal.mp hxy
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    calc
      ((Aᴴ ^ xy.1 * A ^ xy.2).trace - (Bᴴ ^ xy.1 * B ^ xy.2).trace) * w ^ (2 * xy.2) =
          (w * star w) ^ xy.1 * w ^ (2 * xy.2) *
            ((Aᴴ ^ xy.1 * A ^ xy.2).trace - (Bᴴ ^ xy.1 * B ^ xy.2).trace) := by
        rw [hws, one_pow, one_mul, mul_comm]
      _ = w ^ n * (star w ^ xy.1 * w ^ xy.2 *
            ((Aᴴ ^ xy.1 * A ^ xy.2).trace - (Bᴴ ^ xy.1 * B ^ xy.2).trace)) := by
        have hwpow :
            (w * star w) ^ xy.1 * w ^ (2 * xy.2) =
              w ^ (xy.1 + xy.2) * (star w ^ xy.1 * w ^ xy.2) := by
          rw [mul_pow, pow_add, two_mul, pow_add]
          ring
        rw [← hxy_eq, ← mul_assoc, hwpow]
  have hP_inf : {z : ℂ | P.IsRoot z}.Infinite := by
    have hinj : Set.InjOn (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) (Set.Ioo 0 1) := by
      intro θ₁ hθ₁ θ₂ hθ₂ hθ
      have hre := congrArg Complex.re hθ
      simp only [Complex.exp_ofReal_mul_I_re] at hre
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      exact Real.strictAntiOn_cos.injOn
        ⟨hθ₁.1.le, hθ₁.2.le.trans hpi⟩ ⟨hθ₂.1.le, hθ₂.2.le.trans hpi⟩ hre
    have himg : ((fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) '' Set.Ioo 0 1).Infinite :=
      (Set.Ioo_infinite (zero_lt_one' ℝ)).image hinj
    refine himg.mono ?_
    rintro z ⟨θ, hθ, rfl⟩
    exact hP_root θ hθ
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hP_inf
  have hcoeff := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff (2 * k)) hP0
  rw [Polynomial.coeff_zero] at hcoeff
  change (Polynomial.lcoeff ℂ (2 * k)) P = 0 at hcoeff
  rw [map_sum] at hcoeff
  have hsingle :
      (∑ xy ∈ Finset.antidiagonal n,
        (Polynomial.lcoeff ℂ (2 * k))
          (Polynomial.C ((Aᴴ ^ xy.1 * A ^ xy.2).trace - (Bᴴ ^ xy.1 * B ^ xy.2).trace) *
            Polynomial.X ^ (2 * xy.2))) =
        (Aᴴ ^ j * A ^ k).trace - (Bᴴ ^ j * B ^ k).trace := by
    rw [Finset.sum_eq_single (j, k)]
    · change (Polynomial.C ((Aᴴ ^ j * A ^ k).trace - (Bᴴ ^ j * B ^ k).trace) *
        Polynomial.X ^ (2 * k)).coeff (2 * k) = _
      rw [Polynomial.coeff_C_mul_X_pow]
      simp
    · intro xy hxy hne
      have hxy_eq : xy.1 + xy.2 = j + k := Finset.mem_antidiagonal.mp hxy
      change (Polynomial.C ((Aᴴ ^ xy.1 * A ^ xy.2).trace - (Bᴴ ^ xy.1 * B ^ xy.2).trace) *
        Polynomial.X ^ (2 * xy.2)).coeff (2 * k) = 0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      intro heq
      exfalso
      apply hne
      ext
      · dsimp only; omega
      · dsimp only; omega
    · intro hmem
      exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))
  rw [hsingle, sub_eq_zero] at hcoeff
  exact hcoeff

/-- **Fortier Bourque–Ransford polynomial Frobenius identity**: if `A` and `B` have super-identical
pseudospectra, then `p(A)` and `p(B)` have equal sums of squared singular values for every
polynomial `p`. -/
theorem HasSuperIdenticalPseudospectra.sum_sq_singularValues_aeval {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (h : HasSuperIdenticalPseudospectra A B)
    (p : Polynomial ℂ) :
    ∑ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval A p)).singularValues j ^ 2 =
      ∑ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval B p)).singularValues j ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow]
  have hL : ((∑ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval A p)).singularValues j ^ 2 :
      ℝ) : ℂ) =
      ∑ x : Fin N, ((Matrix.toEuclideanLin (Polynomial.aeval A p)).singularValues x : ℂ) ^ 2 := by
    push_cast; rfl
  have hR : ((∑ j : Fin N, (Matrix.toEuclideanLin (Polynomial.aeval B p)).singularValues j ^ 2 :
      ℝ) : ℂ) =
      ∑ x : Fin N, ((Matrix.toEuclideanLin (Polynomial.aeval B p)).singularValues x : ℂ) ^ 2 := by
    push_cast; rfl
  rw [← hL, ← hR, sum_sq_singularValues_eq_trace_conjTranspose_mul,
    sum_sq_singularValues_eq_trace_conjTranspose_mul,
    trace_conjTranspose_aeval_mul_aeval, trace_conjTranspose_aeval_mul_aeval]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trace_conjTranspose_pow_mul_pow_eq h j k]

end PolynomialFrobenius

/-! ### Part 2: Armentia–Gracia–Velasco similarity theorem -/

section MatrixSimilarity

private lemma singularValues_mul_mul_le {N : ℕ} (X Y Z : Matrix (Fin N) (Fin N) ℂ) (i : ℕ) :
    (Matrix.toEuclideanLin (X * Y * Z)).singularValues i ≤
      ‖X‖ * (Matrix.toEuclideanLin Y).singularValues i * ‖Z‖ := by
  have hnorm (M : Matrix (Fin N) (Fin N) ℂ) (y : EuclideanSpace ℂ (Fin N)) :
      ‖Matrix.toEuclideanLin M y‖ ≤ ‖M‖ * ‖y‖ := by
    simpa [Matrix.l2_opNorm_def] using
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm y
  have hcomp1 : (Matrix.toEuclideanLin (X * Y * Z)).singularValues i ≤
      ‖X‖ * (Matrix.toEuclideanLin (Y * Z)).singularValues i := by
    rw [Matrix.mul_assoc]
    have hm : Matrix.toEuclideanLin (X * (Y * Z)) =
        Matrix.toEuclideanLin X ∘ₗ Matrix.toEuclideanLin (Y * Z) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hm]
    exact LinearMap.singularValues_comp_le _ _ (hnorm X) i
  have hcomp2 : (Matrix.toEuclideanLin (Y * Z)).singularValues i ≤
      ‖Z‖ * (Matrix.toEuclideanLin Y).singularValues i := by
    rw [← LinearMap.singularValues_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_mul]
    have hm : Matrix.toEuclideanLin (Zᴴ * Yᴴ) =
        Matrix.toEuclideanLin Zᴴ ∘ₗ Matrix.toEuclideanLin Yᴴ := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hm]
    have hle := LinearMap.singularValues_comp_le (Matrix.toEuclideanLin Zᴴ)
      (Matrix.toEuclideanLin Yᴴ) (hnorm Zᴴ) i
    rw [Matrix.l2_opNorm_conjTranspose] at hle
    rw [← LinearMap.singularValues_adjoint (Matrix.toEuclideanLin Y),
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint Y]
    exact hle
  calc
    (Matrix.toEuclideanLin (X * Y * Z)).singularValues i
      ≤ ‖X‖ * (Matrix.toEuclideanLin (Y * Z)).singularValues i := hcomp1
    _ ≤ ‖X‖ * (‖Z‖ * (Matrix.toEuclideanLin Y).singularValues i) :=
        mul_le_mul_of_nonneg_left hcomp2 (norm_nonneg X)
    _ = ‖X‖ * (Matrix.toEuclideanLin Y).singularValues i * ‖Z‖ := by ring

private lemma conjTranspose_sigmaBlockDiag {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) :
    (Matrix.sigmaBlockDiag r hsum B)ᴴ =
      Matrix.sigmaBlockDiag r hsum (fun i ↦ (B i)ᴴ) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.sigmaBlockDiag_def, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [← Matrix.conjTranspose_apply, Matrix.blockDiagonal'_conjTranspose]

private lemma charpoly_sigmaBlockDiag {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) :
    (Matrix.sigmaBlockDiag r hsum B).charpoly = ∏ i : Fin p, (B i).charpoly := by
  rw [Matrix.sigmaBlockDiag_def, Matrix.charpoly_reindex, Matrix.charpoly]
  have hcharm :
      (Matrix.blockDiagonal' B).charmatrix =
        Matrix.blockDiagonal' (fun i ↦ (B i).charmatrix) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂
    · subst hi
      simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, Sigma.ext_iff]
    · simp [hi, Matrix.blockDiagonal'_apply_ne _ _ _ hi]
  rw [hcharm, Matrix.det_blockDiagonal']
  rfl

private noncomputable def multisetSqSingularValues {m : ℕ}
    (X : Matrix (Fin m) (Fin m) ℂ) : Multiset ℝ :=
  Finset.univ.val.map fun j : Fin m ↦ (Matrix.toEuclideanLin X).singularValues j ^ 2

private lemma multisetSqSingularValues_eq_roots_charpoly {m : ℕ}
    (X : Matrix (Fin m) (Fin m) ℂ) :
    multisetSqSingularValues X = ((Xᴴ * X).charpoly.roots).map Complex.re := by
  let T := Matrix.toEuclideanLin X
  have hsym := T.isSymmetric_adjoint_comp_self
  have hchar : (T.adjoint ∘ₗ T).charpoly = (Xᴴ * X).charpoly := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hmul : Matrix.toEuclideanLin Xᴴ ∘ₗ Matrix.toEuclideanLin X =
        Matrix.toEuclideanLin (Xᴴ * X) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hmul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
  have hroots := hsym.roots_charpoly_eq_eigenvalues finrank_euclideanSpace_fin
  rw [hchar] at hroots
  have hre := congrArg (Multiset.map Complex.re) hroots
  rw [Multiset.map_map] at hre
  have hmap : (Complex.re ∘ (RCLike.ofReal ∘ hsym.eigenvalues finrank_euclideanSpace_fin)) =
      fun j : Fin m ↦ T.singularValues j ^ 2 := by
    funext j
    simp [Function.comp_apply, T.sq_singularValues_fin finrank_euclideanSpace_fin j]
  rw [hmap] at hre
  exact hre.symm

private lemma multisetSqSingularValues_sigmaBlockDiag {p n : ℕ} (r : Fin p → ℕ)
    (hsum : ∑ i, r i = n) (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) :
    multisetSqSingularValues (Matrix.sigmaBlockDiag r hsum B) =
      Finset.univ.val.bind fun i : Fin p ↦ multisetSqSingularValues (B i) := by
  rw [multisetSqSingularValues_eq_roots_charpoly, conjTranspose_sigmaBlockDiag,
    ← Matrix.sigmaBlockDiag_mul, charpoly_sigmaBlockDiag]
  have hne : (∏ i : Fin p, ((B i)ᴴ * B i).charpoly) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Matrix.charpoly_monic _).ne_zero
  rw [Polynomial.roots_prod _ _ hne, Multiset.map_bind]
  congr 1
  funext i
  exact (multisetSqSingularValues_eq_roots_charpoly (B i)).symm

private lemma multiset_countP_bind {α β : Type*} (s : Multiset α) (f : α → Multiset β)
    (P : β → Prop) [DecidablePred P] :
    (s.bind f).countP P = (s.map fun i ↦ (f i).countP P).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_bind, Multiset.countP_add, ih]

private lemma card_singularValues_le_sigmaBlockDiag {p n : ℕ} (r : Fin p → ℕ)
    (hsum : ∑ i, r i = n) (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    (Finset.univ.filter fun j : Fin n ↦
      (Matrix.toEuclideanLin (Matrix.sigmaBlockDiag r hsum B)).singularValues j ≤ t).card =
      ∑ i : Fin p, (Finset.univ.filter fun a : Fin (r i) ↦
        (Matrix.toEuclideanLin (B i)).singularValues a ≤ t).card := by
  classical
  have hcard_eq : ∀ {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ),
      (Finset.univ.filter fun j : Fin m ↦ (Matrix.toEuclideanLin X).singularValues j ≤ t).card =
        (multisetSqSingularValues X).countP (· ≤ t ^ 2) := by
    intro m X
    rw [multisetSqSingularValues, Multiset.countP_map]
    have hfilt : (Multiset.filter (fun j : Fin m ↦
        (Matrix.toEuclideanLin X).singularValues j ^ 2 ≤ t ^ 2) Finset.univ.val) =
        (Finset.univ.filter fun j : Fin m ↦
          (Matrix.toEuclideanLin X).singularValues j ≤ t).val := by
      rw [Finset.filter_val]
      refine Multiset.filter_congr fun j _ ↦ ?_
      have hnonneg : 0 ≤ (Matrix.toEuclideanLin X).singularValues j :=
        (Matrix.toEuclideanLin X).singularValues_nonneg j
      exact sq_le_sq₀ hnonneg ht
    rw [hfilt]
    rfl
  rw [hcard_eq, multisetSqSingularValues_sigmaBlockDiag, multiset_countP_bind]
  change (Finset.univ.val.map fun i : Fin p ↦
      (multisetSqSingularValues (B i)).countP (· ≤ t ^ 2)).sum =
    ∑ i : Fin p, (Finset.univ.filter fun a : Fin (r i) ↦
      (Matrix.toEuclideanLin (B i)).singularValues a ≤ t).card
  simp_rw [← hcard_eq]
  rfl

private lemma exists_block_singularValue_eq {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) (j : Fin n) :
    ∃ (i : Fin p) (a : Fin (r i)),
      (Matrix.toEuclideanLin (Matrix.sigmaBlockDiag r hsum B)).singularValues j =
        (Matrix.toEuclideanLin (B i)).singularValues a := by
  have hmem : (Matrix.toEuclideanLin (Matrix.sigmaBlockDiag r hsum B)).singularValues j ^ 2 ∈
      multisetSqSingularValues (Matrix.sigmaBlockDiag r hsum B) :=
    Multiset.mem_map_of_mem _ (Finset.mem_univ j)
  rw [multisetSqSingularValues_sigmaBlockDiag, Multiset.mem_bind] at hmem
  obtain ⟨i, _, hi⟩ := hmem
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hi
  refine ⟨i, a, ?_⟩
  exact (sq_eq_sq₀
    ((Matrix.toEuclideanLin (Matrix.sigmaBlockDiag r hsum B)).singularValues_nonneg j)
    ((Matrix.toEuclideanLin (B i)).singularValues_nonneg a)).mp ha.symm

private lemma l2OpNorm_superdiagonalShift_le_one (m : ℕ) :
    ‖(TauCeti.superdiagonalShift m : Matrix (Fin m) (Fin m) ℂ)‖ ≤ 1 := by
  let T : Matrix (Fin m) (Fin m) ℂ := TauCeti.superdiagonalShift m
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.norm_sq_eq_of_L2]
  cases m with
  | zero => simp
  | succ k =>
    have hmul (i : Fin (k + 1)) :
        (T *ᵥ x) i = if h : (i : ℕ) + 1 < k + 1 then x ⟨(i : ℕ) + 1, h⟩ else 0 := by
      have h1 := PaperLib.Matrix.superdiagonalShift_pow_mulVec_apply 1
        (fun j : Fin (k + 1) ↦ x j) i
      simpa only [pow_one] using h1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hlast : (T *ᵥ x) (Fin.last k) = 0 := by simp [hmul]
    rw [hlast, norm_zero, sq, mul_zero, add_zero]
    refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : (j.castSucc : ℕ) + 1 < k + 1 := by simp [j.isLt]
    rw [hmul j.castSucc]
    simp only [hj, ↓reduceDIte]
    have hsucc : (⟨(j.castSucc : ℕ) + 1, hj⟩ : Fin (k + 1)) = j.succ := by ext; simp
    rw [hsucc]

private lemma singularValues_upperJordanBlock_of_ne {m : ℕ} (hm : 0 < m)
    {δ : ℂ} {c : ℝ} (hc : 0 < c) (hδ : c ≤ ‖δ‖) (a : Fin m) :
    (c⁻¹ * ∑ t ∈ Finset.range m, c⁻¹ ^ t)⁻¹ ≤
      (Matrix.toEuclideanLin (Matrix.upperJordanBlock m δ)).singularValues a := by
  have hδ0 : δ ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hc hδ).ne'
  let S : Matrix (Fin m) (Fin m) ℂ := TauCeti.superdiagonalShift m
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.upperJordanBlock m δ
  let Minv : Matrix (Fin m) (Fin m) ℂ := δ⁻¹ • PaperLib.Matrix.superdiagonalShiftInv m δ⁻¹
  have hM_eq : M = δ • (1 + δ⁻¹ • S) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hδ0, one_smul]
    have hsc : δ • (1 : Matrix (Fin m) (Fin m) ℂ) = Matrix.scalar (Fin m) δ := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc]
    exact Matrix.upperJordanBlock_def m δ
  have hleft : Minv * M = 1 := by
    rw [hM_eq, smul_mul_smul_comm, inv_mul_cancel₀ hδ0, one_smul]
    exact PaperLib.Matrix.superdiagonalShiftInv_mul_one_add_smul_superdiagonalShift m δ⁻¹
  have hMinv_le : ‖Minv‖ ≤ c⁻¹ * ∑ t ∈ Finset.range m, c⁻¹ ^ t := by
    have hinv_le : ‖δ⁻¹‖ ≤ c⁻¹ := by
      rw [norm_inv]
      exact (inv_le_inv₀ (hc.trans_le hδ) hc).mpr hδ
    have hS_pow (t : ℕ) : ‖S ^ t‖ ≤ 1 :=
      (l2OpNorm_pow_le hm S t).trans
        (pow_le_one₀ (norm_nonneg S) (l2OpNorm_superdiagonalShift_le_one m))
    calc
      ‖Minv‖ = ‖δ⁻¹‖ * ‖PaperLib.Matrix.superdiagonalShiftInv m δ⁻¹‖ := norm_smul _ _
      _ = ‖δ⁻¹‖ * ‖∑ t ∈ Finset.range m, (-δ⁻¹) ^ t • S ^ t‖ := by
        rw [PaperLib.Matrix.superdiagonalShiftInv_def]
      _ ≤ ‖δ⁻¹‖ * ∑ t ∈ Finset.range m, ‖(-δ⁻¹) ^ t • S ^ t‖ := by
        gcongr
        exact norm_sum_le _ _
      _ ≤ ‖δ⁻¹‖ * ∑ t ∈ Finset.range m, ‖δ⁻¹‖ ^ t := by
        gcongr with t _
        rw [norm_smul, norm_pow, norm_neg]
        exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) t) (hS_pow t)
      _ ≤ c⁻¹ * ∑ t ∈ Finset.range m, c⁻¹ ^ t := by gcongr
  set B₀ : ℝ := c⁻¹ * ∑ t ∈ Finset.range m, c⁻¹ ^ t
  have hB₀_pos : 0 < B₀ := by
    have hsum_pos : 1 ≤ ∑ t ∈ Finset.range m, c⁻¹ ^ t := by
      have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
      calc
        1 = c⁻¹ ^ 0 := (pow_zero _).symm
        _ ≤ ∑ t ∈ Finset.range m, c⁻¹ ^ t :=
          Finset.single_le_sum (fun t _ ↦ pow_nonneg (inv_nonneg.mpr hc.le) t) h0
    exact mul_pos (inv_pos.mpr hc) (zero_lt_one.trans_le hsum_pos)
  have hnorm_id : ∀ x : EuclideanSpace ℂ (Fin m),
      ‖(LinearMap.id : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) x‖ ≤
        B₀ * ‖Matrix.toEuclideanLin M x‖ := by
    intro x
    have hx : x = Matrix.toEuclideanLin Minv (Matrix.toEuclideanLin M x) := by
      have hm_comp : Matrix.toEuclideanLin (Minv * M) =
          Matrix.toEuclideanLin Minv ∘ₗ Matrix.toEuclideanLin M := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      have hid := congrArg (fun M' ↦ Matrix.toEuclideanLin M' x) hleft
      simpa [hm_comp, Matrix.toEuclideanLin, Matrix.toLpLin_one] using hid.symm
    calc
      ‖(LinearMap.id : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) x‖ = ‖x‖ := rfl
      _ = ‖Matrix.toEuclideanLin Minv (Matrix.toEuclideanLin M x)‖ := by conv_lhs => rw [hx]
      _ ≤ ‖Minv‖ * ‖Matrix.toEuclideanLin M x‖ := by
        simpa [Matrix.l2_opNorm_def] using
          ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Minv).le_opNorm
            (Matrix.toEuclideanLin M x)
      _ ≤ B₀ * ‖Matrix.toEuclideanLin M x‖ :=
        mul_le_mul_of_nonneg_right hMinv_le (norm_nonneg _)
  have hsv := LinearMap.singularValues_le_mul_of_norm_apply_le hnorm_id (a : ℕ)
  have hid_sv :
      (LinearMap.id : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)).singularValues a =
        1 := by
    let b := EuclideanSpace.basisFun (Fin m) ℂ
    have hid_eq : (LinearMap.id : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) =
        Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal fun _ : Fin m ↦ (1 : ℂ)) := by
      rw [Matrix.diagonal_one, Matrix.toLin_one]
    rw [hid_eq, Matrix.singularValues_toLin_diagonal b (fun _ ↦ (1 : ℂ)) (Equiv.refl _)
      (fun _ _ _ ↦ by simp)]
    simp
  rw [hid_sv] at hsv
  exact (inv_le_iff_one_le_mul₀' hB₀_pos).mpr hsv

private lemma singularValues_upperJordanBlock_pos {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    let M := Matrix.upperJordanBlock m (ε : ℂ)
    (∀ a : Fin m, (Matrix.toEuclideanLin M).singularValues a ≤ 2) ∧
      (∀ a : Fin m, (a : ℕ) + 1 < m → 1 / 2 ≤ (Matrix.toEuclideanLin M).singularValues a) ∧
      ((1 / 2 : ℝ) ^ (m - 1) * ε ^ m ≤ (Matrix.toEuclideanLin M).singularValues (m - 1) ∧
        (Matrix.toEuclideanLin M).singularValues (m - 1) ≤ 2 ^ (m - 1) * ε ^ m) := by
  intro M
  let T : Matrix (Fin m) (Fin m) ℂ := TauCeti.superdiagonalShift m
  have hM_norm : ‖M‖ ≤ 2 := by
    have hM_def : M = (ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + T := by
      dsimp only [M]
      rw [Matrix.upperJordanBlock_def]
      congr 1
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hM_def]
    calc
      ‖(ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) + T‖ ≤
          ‖(ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)‖ + ‖T‖ := norm_add_le _ _
      _ = ‖(ε : ℂ)‖ * ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖ + ‖T‖ := by rw [norm_smul]
      _ ≤ ε * 1 + 1 := by
        rw [Complex.norm_of_nonneg hε0.le, l2OpNorm_one_of_pos hm]
        gcongr
        exact l2OpNorm_superdiagonalShift_le_one m
      _ ≤ 2 := by linarith
  have h_all_le : ∀ a : Fin m, (Matrix.toEuclideanLin M).singularValues a ≤ 2 := by
    intro a
    refine LinearMap.singularValues_le_of_norm_apply_le zero_le_two (fun x ↦ ?_) a
    have hx : ‖Matrix.toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖ := by
      simpa [Matrix.l2_opNorm_def] using
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm x
    exact hx.trans (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg x))
  have h_head_ge :
      ∀ a : Fin m, (a : ℕ) + 1 < m → 1 / 2 ≤ (Matrix.toEuclideanLin M).singularValues a := by
    intro a ha
    cases m with
    | zero => omega
    | succ k =>
      let b := EuclideanSpace.basisFun (Fin (k + 1)) ℂ
      let emb : Fin k → Fin (k + 1) := Fin.succ
      let V : Submodule ℂ (EuclideanSpace ℂ (Fin (k + 1))) :=
        Submodule.span ℂ (Set.range fun j : Fin k ↦ b (emb j))
      have hV_dim : Module.finrank ℂ V = k := by
        have hind : LinearIndependent ℂ (fun j : Fin k ↦ b (emb j)) :=
          b.toBasis.linearIndependent.comp emb (Fin.succ_injective k)
        rw [finrank_span_eq_card hind, Fintype.card_fin]
      have hV_zero : ∀ x ∈ V, x 0 = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨j, rfl⟩ := hy
          simp [b, emb, EuclideanSpace.basisFun_apply]
        | zero => simp
        | add u v _ _ hu hv => simp [hu, hv]
        | smul c u _ hu => simp [hu]
      have hT_iso : ∀ x ∈ V, ‖Matrix.toEuclideanLin T x‖ = ‖x‖ := by
        intro x hx
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.norm_sq_eq_of_L2]
        have hmul (i : Fin (k + 1)) :
            (T *ᵥ x) i = if h : (i : ℕ) + 1 < k + 1 then x ⟨(i : ℕ) + 1, h⟩ else 0 := by
          have h1 := PaperLib.Matrix.superdiagonalShift_pow_mulVec_apply 1
            (fun j : Fin (k + 1) ↦ x j) i
          simpa only [pow_one] using h1
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        have hlast : (T *ᵥ x) (Fin.last k) = 0 := by simp [hmul]
        rw [hlast, norm_zero, sq, mul_zero, add_zero, hV_zero x hx, norm_zero, sq, mul_zero,
          zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (j.castSucc : ℕ) + 1 < k + 1 := by simp [j.isLt]
        rw [hmul j.castSucc]
        simp only [hj, ↓reduceDIte]
        have hsucc : (⟨(j.castSucc : ℕ) + 1, hj⟩ : Fin (k + 1)) = j.succ := by ext; simp
        rw [hsucc]
      have hM_low : ∀ x ∈ V, 1 / 2 * ‖x‖ ≤ ‖Matrix.toEuclideanLin M x‖ := by
        intro x hx
        have hMx : Matrix.toEuclideanLin M x = Matrix.toEuclideanLin T x + (ε : ℂ) • x := by
          have hM_def : M = T + (ε : ℂ) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) := by
            change Matrix.upperJordanBlock (k + 1) (ε : ℂ) =
              TauCeti.superdiagonalShift (k + 1) +
                (ε : ℂ) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
            rw [Matrix.upperJordanBlock_def, add_comm (Matrix.scalar (Fin (k + 1)) (ε : ℂ))]
            congr 1
            ext i j
            simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
          rw [hM_def, map_add, map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
            LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
        calc
          1 / 2 * ‖x‖ ≤ (1 - ε) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
          _ = ‖Matrix.toEuclideanLin T x‖ - ‖(ε : ℂ) • x‖ := by
            rw [hT_iso x hx, norm_smul, Complex.norm_of_nonneg hε0.le]
            ring
          _ ≤ ‖Matrix.toEuclideanLin T x + (ε : ℂ) • x‖ := by
            simpa [sub_neg_eq_add] using
              norm_sub_norm_le (Matrix.toEuclideanLin T x) (-((ε : ℂ) • x))
          _ = ‖Matrix.toEuclideanLin M x‖ := by rw [hMx]
      let L := Matrix.toEuclideanLin M
      have hsym := L.isSymmetric_adjoint_comp_self
      have ha_le : (a : ℕ) + 1 ≤ Module.finrank ℂ V := by
        rw [hV_dim]
        exact Nat.lt_succ_iff.mp ha
      obtain ⟨x, hxV, hx1, hx_ray⟩ :=
        hsym.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
          finrank_euclideanSpace_fin a V ha_le
      have hray_eq : RCLike.re (inner ℂ ((L.adjoint ∘ₗ L) x) x) = ‖L x‖ ^ 2 := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
      have hlow := hM_low x hxV
      rw [hx1, mul_one] at hlow
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ L.singularValues a ^ 2 := by
        rw [L.sq_singularValues_fin finrank_euclideanSpace_fin a]
        calc
          (1 / 2 : ℝ) ^ 2 ≤ ‖L x‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hlow 2
          _ = RCLike.re (inner ℂ ((L.adjoint ∘ₗ L) x) x) := hray_eq.symm
          _ ≤ hsym.eigenvalues finrank_euclideanSpace_fin a := hx_ray
      exact (pow_le_pow_iff_left₀ (by norm_num) (L.singularValues_nonneg a) two_ne_zero).mp hsq
  refine ⟨h_all_le, h_head_ge, ?_⟩
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hdet : M.det = (ε : ℂ) ^ m := by
    rw [Matrix.det_of_isUpperTriangular (Matrix.upperJordanBlock_isUpperTriangular m (ε : ℂ))]
    simp
  have hprod : ∏ a : Fin m, (Matrix.toEuclideanLin M).singularValues a = ε ^ m := by
    rw [Matrix.prod_singularValues_eq_norm_det M, hdet, norm_pow, Complex.norm_of_nonneg hε0.le]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ lastIdx)] at hprod
  have herase_card : (Finset.univ.erase lastIdx : Finset (Fin m)).card = m - 1 := by
    simp [Finset.card_erase_of_mem]
  have herase_bounds :
      (1 / 2 : ℝ) ^ (m - 1) ≤
          ∏ a ∈ Finset.univ.erase lastIdx, (Matrix.toEuclideanLin M).singularValues a ∧
        ∏ a ∈ Finset.univ.erase lastIdx, (Matrix.toEuclideanLin M).singularValues a ≤
          2 ^ (m - 1) := by
    have hmem_lt : ∀ a ∈ Finset.univ.erase lastIdx, (a : ℕ) + 1 < m := by
      intro a ha
      have hne : a ≠ lastIdx := (Finset.mem_erase.mp ha).1
      have hval : (a : ℕ) ≠ m - 1 := fun hv ↦ hne (Fin.ext hv)
      have halt : (a : ℕ) < m := a.isLt
      omega
    constructor
    · calc
        (1 / 2 : ℝ) ^ (m - 1) = ∏ _a ∈ Finset.univ.erase lastIdx, (1 / 2 : ℝ) := by
          rw [Finset.prod_const, herase_card]
        _ ≤ ∏ a ∈ Finset.univ.erase lastIdx, (Matrix.toEuclideanLin M).singularValues a :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun a ha ↦ h_head_ge a (hmem_lt a ha)
    · calc
        ∏ a ∈ Finset.univ.erase lastIdx, (Matrix.toEuclideanLin M).singularValues a ≤
            ∏ _a ∈ Finset.univ.erase lastIdx, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun a _ ↦ (Matrix.toEuclideanLin M).singularValues_nonneg a)
            fun a _ ↦ h_all_le a
        _ = 2 ^ (m - 1) := by rw [Finset.prod_const, herase_card]
  have hslast_nn : 0 ≤ (Matrix.toEuclideanLin M).singularValues lastIdx :=
    (Matrix.toEuclideanLin M).singularValues_nonneg lastIdx
  change (1 / 2 : ℝ) ^ (m - 1) * ε ^ m ≤ (Matrix.toEuclideanLin M).singularValues lastIdx ∧
    (Matrix.toEuclideanLin M).singularValues lastIdx ≤ 2 ^ (m - 1) * ε ^ m
  constructor
  · have hmul : ε ^ m ≤ 2 ^ (m - 1) * (Matrix.toEuclideanLin M).singularValues lastIdx := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right herase_bounds.2 hslast_nn
    calc
      (1 / 2 : ℝ) ^ (m - 1) * ε ^ m ≤
          (1 / 2 : ℝ) ^ (m - 1) *
            (2 ^ (m - 1) * (Matrix.toEuclideanLin M).singularValues lastIdx) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (Matrix.toEuclideanLin M).singularValues lastIdx := by
        rw [← mul_assoc, ← mul_pow]; norm_num
  · have hmul :
        (1 / 2 : ℝ) ^ (m - 1) * (Matrix.toEuclideanLin M).singularValues lastIdx ≤ ε ^ m := by
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right herase_bounds.1 hslast_nn
    calc
      (Matrix.toEuclideanLin M).singularValues lastIdx =
          2 ^ (m - 1) *
            ((1 / 2 : ℝ) ^ (m - 1) * (Matrix.toEuclideanLin M).singularValues lastIdx) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ 2 ^ (m - 1) * ε ^ m := mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma singularValues_sub_smul_le_of_isSimilar {N : ℕ}
    {X₁ X₂ J₁' J₂' : Matrix (Fin N) (Fin N) ℂ}
    (P₁' P₂' : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (h₁' : P₁'.val * X₁ * P₁'.inv = J₁') (h₂' : P₂'.val * X₂ * P₂'.inv = J₂')
    (hXY : ∀ z : ℂ, ∀ i : Fin N,
      (Matrix.toEuclideanLin (X₁ - z • 1)).singularValues i =
        (Matrix.toEuclideanLin (X₂ - z • 1)).singularValues i)
    (z : ℂ) (i : Fin N) :
    (Matrix.toEuclideanLin (J₁' - z • 1)).singularValues i ≤
      (max (‖P₁'.val‖ * ‖P₁'.inv‖) 1 * max (‖P₂'.val‖ * ‖P₂'.inv‖) 1) *
        (Matrix.toEuclideanLin (J₂' - z • 1)).singularValues i := by
  have hJ₁_eq : J₁' - z • 1 = P₁'.val * (X₁ - z • 1) * P₁'.inv := by
    rw [mul_sub, sub_mul, ← h₁', mul_smul_comm, smul_mul_assoc, Matrix.mul_one, P₁'.val_inv]
  have hX₂_eq : X₂ - z • 1 = P₂'.inv * (J₂' - z • 1) * P₂'.val := by
    have hJ₂_eq : J₂' - z • 1 = P₂'.val * (X₂ - z • 1) * P₂'.inv := by
      rw [mul_sub, sub_mul, ← h₂', mul_smul_comm, smul_mul_assoc, Matrix.mul_one, P₂'.val_inv]
    calc
      X₂ - z • 1 = P₂'.inv * (P₂'.val * (X₂ - z • 1) * P₂'.inv) * P₂'.val := by
        simp [Matrix.mul_assoc]
      _ = P₂'.inv * (J₂' - z • 1) * P₂'.val := by rw [← hJ₂_eq]
  have hJ₁_le : (Matrix.toEuclideanLin (J₁' - z • 1)).singularValues i ≤
      max (‖P₁'.val‖ * ‖P₁'.inv‖) 1 *
        (Matrix.toEuclideanLin (X₁ - z • 1)).singularValues i := by
    rw [hJ₁_eq]
    have hmul := singularValues_mul_mul_le P₁'.val (X₁ - z • 1) P₁'.inv i
    have hre : ‖P₁'.val‖ * (Matrix.toEuclideanLin (X₁ - z • 1)).singularValues i * ‖P₁'.inv‖ =
        (‖P₁'.val‖ * ‖P₁'.inv‖) *
          (Matrix.toEuclideanLin (X₁ - z • 1)).singularValues i := by ring
    have hmax : (‖P₁'.val‖ * ‖P₁'.inv‖) *
          (Matrix.toEuclideanLin (X₁ - z • 1)).singularValues i ≤
        max (‖P₁'.val‖ * ‖P₁'.inv‖) 1 *
          (Matrix.toEuclideanLin (X₁ - z • 1)).singularValues i :=
      mul_le_mul_of_nonneg_right (le_max_left _ _)
        ((Matrix.toEuclideanLin (X₁ - z • 1)).singularValues_nonneg i)
    exact hmul.trans (hre.symm ▸ hmax)
  have hX₂_le : (Matrix.toEuclideanLin (X₂ - z • 1)).singularValues i ≤
      max (‖P₂'.val‖ * ‖P₂'.inv‖) 1 *
        (Matrix.toEuclideanLin (J₂' - z • 1)).singularValues i := by
    rw [hX₂_eq]
    have hmul := singularValues_mul_mul_le P₂'.inv (J₂' - z • 1) P₂'.val i
    have hre : ‖P₂'.inv‖ * (Matrix.toEuclideanLin (J₂' - z • 1)).singularValues i * ‖P₂'.val‖ =
        (‖P₂'.val‖ * ‖P₂'.inv‖) *
          (Matrix.toEuclideanLin (J₂' - z • 1)).singularValues i := by ring
    have hmax : (‖P₂'.val‖ * ‖P₂'.inv‖) *
          (Matrix.toEuclideanLin (J₂' - z • 1)).singularValues i ≤
        max (‖P₂'.val‖ * ‖P₂'.inv‖) 1 *
          (Matrix.toEuclideanLin (J₂' - z • 1)).singularValues i :=
      mul_le_mul_of_nonneg_right (le_max_left _ _)
        ((Matrix.toEuclideanLin (J₂' - z • 1)).singularValues_nonneg i)
    exact hmul.trans (hre.symm ▸ hmax)
  rw [hXY z i] at hJ₁_le
  exact hJ₁_le.trans
    ((mul_le_mul_of_nonneg_left hX₂_le (by positivity)).trans_eq (by ring))

private lemma jordanBlock_dichotomy {N p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ i, r i = N) (hr : ∀ i, 0 < r i)
    {ν : ℂ} {k : ℕ} {d ε : ℝ} (hd_blk : ∀ i, μ i ≠ ν → d ≤ ‖μ i - ν‖)
    (hε_pos : 0 < ε) (hε_lt_qtr : ε < 1 / 4) (hε_lt_c : ε < d / 2) :
    let c := d / 2
    let B₁ := c⁻¹ * ∑ t ∈ Finset.range (N + 1), c⁻¹ ^ t
    let c₀ := min (1 / 2) B₁⁻¹
    let L := 2 ^ N * ε ^ (k + 1)
    let U := min c₀ ((1 / 2 : ℝ) ^ N * ε ^ k)
    L < U →
    (∀ j : Fin N,
      (Matrix.toEuclideanLin
          (Matrix.jordanNormalMatrix r μ hsum - (ν - (ε : ℂ)) • 1)).singularValues j ≤ L ∨
        U ≤ (Matrix.toEuclideanLin
          (Matrix.jordanNormalMatrix r μ hsum - (ν - (ε : ℂ)) • 1)).singularValues j) ∧
    (Finset.univ.filter fun j : Fin N ↦
      (Matrix.toEuclideanLin
          (Matrix.jordanNormalMatrix r μ hsum - (ν - (ε : ℂ)) • 1)).singularValues j ≤ L).card =
      (Finset.univ.filter fun i : Fin p ↦ μ i = ν ∧ k < r i).card := by
  classical
  intro c B₁ c₀ L U hL_lt_U
  have hc_pos : 0 < c := hε_pos.trans hε_lt_c
  have hB₁_pos : 0 < B₁ := by
    have hsum_pos : 1 ≤ ∑ t ∈ Finset.range (N + 1), c⁻¹ ^ t := by
      calc
        1 = c⁻¹ ^ 0 := (pow_zero _).symm
        _ ≤ ∑ t ∈ Finset.range (N + 1), c⁻¹ ^ t :=
          Finset.single_le_sum (fun t _ ↦ pow_nonneg (inv_nonneg.mpr hc_pos.le) t)
            (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    exact mul_pos (inv_pos.mpr hc_pos) (zero_lt_one.trans_le hsum_pos)
  have hc₀_half : c₀ ≤ 1 / 2 := min_le_left _ _
  have hε_le_one : ε ≤ 1 := hε_lt_qtr.le.trans (by norm_num)
  have hL_pos : 0 < L := by positivity
  let z : ℂ := ν - (ε : ℂ)
  let Bblk : ∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) ℂ :=
    fun i ↦ Matrix.upperJordanBlock (r i) ((μ i - ν) + (ε : ℂ))
  have hJ_eq :
      Matrix.jordanNormalMatrix r μ hsum - z • 1 = Matrix.sigmaBlockDiag r hsum Bblk := by
    rw [Matrix.jordanNormalMatrix_def, show z • (1 : Matrix (Fin N) (Fin N) ℂ) =
        algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z by
      simp [Algebra.algebraMap_eq_smul_one]]
    rw [← Matrix.sigmaBlockDiag_algebraMap r hsum z, ← Matrix.sigmaBlockDiag_sub]
    refine congrArg (Matrix.sigmaBlockDiag r hsum) (funext fun i ↦ ?_)
    ext a b
    have hmap : (algebraMap ℂ ℂ) z = z := rfl
    simp only [Pi.sub_apply, Matrix.sub_apply, Matrix.upperJordanBlock_apply,
      Matrix.algebraMap_matrix_apply, hmap, Bblk, z]
    split_ifs <;> ring
  have hblk_small : ∀ (i : Fin p) (a : Fin (r i)),
      μ i = ν → k < r i → (a : ℕ) + 1 = r i →
        (Matrix.toEuclideanLin (Bblk i)).singularValues a ≤ L := by
    intro i a hμi hkr ha_last
    have hri_le : r i ≤ N := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hB_eq : Bblk i = Matrix.upperJordanBlock (r i) (ε : ℂ) := by simp [Bblk, hμi]
    have hpos := singularValues_upperJordanBlock_pos (hr i) hε_pos hε_lt_qtr
    dsimp only at hpos
    have ha_eq : a = ⟨r i - 1, Nat.sub_lt (hr i) zero_lt_one⟩ := by
      ext
      dsimp
      omega
    rw [hB_eq, ha_eq]
    change (Matrix.toEuclideanLin (Matrix.upperJordanBlock (r i) (ε : ℂ))).singularValues
        (r i - 1) ≤ L
    calc
      (Matrix.toEuclideanLin (Matrix.upperJordanBlock (r i) (ε : ℂ))).singularValues (r i - 1) ≤
          2 ^ (r i - 1) * ε ^ r i := hpos.2.2.2
      _ ≤ 2 ^ N * ε ^ (k + 1) := by
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · exact pow_le_pow_right₀ (by norm_num) (by omega)
          · exact pow_le_pow_of_le_one hε_pos.le hε_le_one (by omega)
      _ = L := rfl
  have hblk_large : ∀ (i : Fin p) (a : Fin (r i)),
      ¬ (μ i = ν ∧ k < r i ∧ (a : ℕ) + 1 = r i) →
        U ≤ (Matrix.toEuclideanLin (Bblk i)).singularValues a := by
    intro i a hnot
    have hri_le : r i ≤ N := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    by_cases hμi : μ i = ν
    · have hB_eq : Bblk i = Matrix.upperJordanBlock (r i) (ε : ℂ) := by simp [Bblk, hμi]
      have hpos := singularValues_upperJordanBlock_pos (hr i) hε_pos hε_lt_qtr
      dsimp only at hpos
      rw [hB_eq]
      by_cases ha_last : (a : ℕ) + 1 < r i
      · exact (min_le_left _ _).trans (hc₀_half.trans (hpos.2.1 a ha_last))
      · have ha_eq : (a : ℕ) = r i - 1 := by
          have halt : (a : ℕ) < r i := a.isLt
          omega
        have hnotk : r i ≤ k := by
          by_contra hkr
          rw [not_le] at hkr
          apply hnot
          refine ⟨hμi, hkr, ?_⟩
          have halt : (a : ℕ) < r i := a.isLt
          omega
        rw [ha_eq]
        calc
          U ≤ (1 / 2 : ℝ) ^ N * ε ^ k := min_le_right _ _
          _ ≤ (1 / 2 : ℝ) ^ (r i - 1) * ε ^ r i := by
              refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
              · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              · exact pow_le_pow_of_le_one hε_pos.le hε_le_one hnotk
          _ ≤ (Matrix.toEuclideanLin (Matrix.upperJordanBlock (r i) (ε : ℂ))).singularValues
                (r i - 1) := hpos.2.2.1
    · have hc_le : c ≤ ‖(μ i - ν) + (ε : ℂ)‖ := by
        have hdist := hd_blk i hμi
        calc
          c = d - c := by dsimp [c]; ring
          _ ≤ ‖μ i - ν‖ - ‖-(ε : ℂ)‖ := by
            rw [norm_neg, Complex.norm_of_nonneg hε_pos.le]
            dsimp only [c]
            linarith [hdist, hε_lt_c]
          _ ≤ ‖(μ i - ν) - (-(ε : ℂ))‖ := norm_sub_norm_le _ _
          _ = ‖(μ i - ν) + (ε : ℂ)‖ := by rw [sub_neg_eq_add]
      have hinv_le : B₁⁻¹ ≤ (c⁻¹ * ∑ t ∈ Finset.range (r i), c⁻¹ ^ t)⁻¹ := by
        have hsum_le : c⁻¹ * ∑ t ∈ Finset.range (r i), c⁻¹ ^ t ≤ B₁ := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc_pos.le)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ pow_nonneg (inv_nonneg.mpr hc_pos.le) _
        have hsum_pos : 0 < c⁻¹ * ∑ t ∈ Finset.range (r i), c⁻¹ ^ t := by
          have h0 : 0 ∈ Finset.range (r i) := Finset.mem_range.mpr (hr i)
          have hs : 1 ≤ ∑ t ∈ Finset.range (r i), c⁻¹ ^ t := by
            calc
              1 = c⁻¹ ^ 0 := (pow_zero _).symm
              _ ≤ ∑ t ∈ Finset.range (r i), c⁻¹ ^ t :=
                Finset.single_le_sum (fun t _ ↦ pow_nonneg (inv_nonneg.mpr hc_pos.le) t) h0
          exact mul_pos (inv_pos.mpr hc_pos) (zero_lt_one.trans_le hs)
        exact (inv_le_inv₀ hB₁_pos hsum_pos).mpr hsum_le
      have hge := singularValues_upperJordanBlock_of_ne (hr i) hc_pos hc_le a
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (hinv_le.trans hge))
  have hblk_sv : ∀ (i : Fin p) (a : Fin (r i)),
      (Matrix.toEuclideanLin (Bblk i)).singularValues a ≤ L ∨
        U ≤ (Matrix.toEuclideanLin (Bblk i)).singularValues a := by
    intro i a
    by_cases hcond : μ i = ν ∧ k < r i ∧ (a : ℕ) + 1 = r i
    · exact Or.inl (hblk_small i a hcond.1 hcond.2.1 hcond.2.2)
    · exact Or.inr (hblk_large i a hcond)
  have hblk_card : ∀ i : Fin p,
      (Finset.univ.filter fun a : Fin (r i) ↦
        (Matrix.toEuclideanLin (Bblk i)).singularValues a ≤ L).card =
        if μ i = ν ∧ k < r i then 1 else 0 := by
    intro i
    split_ifs with hcond
    · obtain ⟨hμi, hkr⟩ := hcond
      let lastIdx : Fin (r i) := ⟨r i - 1, Nat.sub_lt (hr i) zero_lt_one⟩
      have hfilt : (Finset.univ.filter fun a : Fin (r i) ↦
          (Matrix.toEuclideanLin (Bblk i)).singularValues a ≤ L) = {lastIdx} := by
        ext a
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and]
        constructor
        · intro haL
          by_contra hne
          have hnot : ¬ (μ i = ν ∧ k < r i ∧ (a : ℕ) + 1 = r i) := by
            intro ⟨_, _, ha_last⟩
            apply hne
            ext
            dsimp [lastIdx]
            omega
          have hge := hblk_large i a hnot
          linarith
        · intro ha_eq
          rw [ha_eq]
          refine hblk_small i lastIdx hμi hkr ?_
          dsimp [lastIdx]
          have hri : 0 < r i := hr i
          omega
      rw [hfilt, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _
      rw [not_le]
      refine hL_lt_U.trans_le (hblk_large i a ?_)
      intro ⟨hμi, hkr, _⟩
      exact hcond ⟨hμi, hkr⟩
  refine ⟨?_, ?_⟩
  · intro j
    rw [hJ_eq]
    obtain ⟨i, a, hja⟩ := exists_block_singularValue_eq r hsum Bblk j
    rw [hja]
    exact hblk_sv i a
  · rw [hJ_eq, card_singularValues_le_sigmaBlockDiag r hsum Bblk hL_pos.le]
    simp_rw [hblk_card]
    rw [Finset.card_filter]

private lemma count_jordanBlocks_gt_eq {N p₁ p₂ : ℕ}
    {r₁ : Fin p₁ → ℕ} {μ₁ : Fin p₁ → ℂ} (hsum₁ : ∑ i, r₁ i = N) (hr₁ : ∀ i, 0 < r₁ i)
    {r₂ : Fin p₂ → ℕ} {μ₂ : Fin p₂ → ℂ} (hsum₂ : ∑ j, r₂ j = N) (hr₂ : ∀ j, 0 < r₂ j)
    {K : ℝ} (hK1 : 1 ≤ K)
    (hcomp_12 : ∀ (z : ℂ) (i : Fin N),
      (Matrix.toEuclideanLin (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁ - z • 1)).singularValues i ≤
        K *
          (Matrix.toEuclideanLin (Matrix.jordanNormalMatrix r₂ μ₂ hsum₂ - z • 1)).singularValues i)
    (hcomp_21 : ∀ (z : ℂ) (i : Fin N),
      (Matrix.toEuclideanLin (Matrix.jordanNormalMatrix r₂ μ₂ hsum₂ - z • 1)).singularValues i ≤
        K *
          (Matrix.toEuclideanLin (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁ - z • 1)).singularValues i)
    (ν : ℂ) (k : ℕ) :
    (Finset.univ.filter fun i : Fin p₁ ↦ μ₁ i = ν ∧ k < r₁ i).card =
      (Finset.univ.filter fun j : Fin p₂ ↦ μ₂ j = ν ∧ k < r₂ j).card := by
  classical
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  let S₁ : Finset ℝ := insert 1 (Finset.univ.image fun i : Fin p₁ ↦
    if μ₁ i = ν then 1 else ‖μ₁ i - ν‖)
  let S₂ : Finset ℝ := insert 1 (Finset.univ.image fun j : Fin p₂ ↦
    if μ₂ j = ν then 1 else ‖μ₂ j - ν‖)
  let d₁ : ℝ := S₁.min' (Finset.insert_nonempty _ _)
  let d₂ : ℝ := S₂.min' (Finset.insert_nonempty _ _)
  let d : ℝ := min d₁ d₂
  have hd_spec : ∀ {p : ℕ} (μ : Fin p → ℂ),
      let S : Finset ℝ := insert 1 (Finset.univ.image fun i : Fin p ↦
        if μ i = ν then 1 else ‖μ i - ν‖)
      0 < S.min' (Finset.insert_nonempty _ _) ∧
        ∀ i : Fin p, μ i ≠ ν → S.min' (Finset.insert_nonempty _ _) ≤ ‖μ i - ν‖ := by
    intro p μ S
    refine ⟨(Finset.lt_min'_iff S _).mpr ?_, fun i hi ↦ Finset.min'_le S _ ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_img
      · norm_num
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx_img
        split_ifs with hμ
        · norm_num
        · exact norm_pos_iff.mpr (sub_ne_zero.mpr hμ)
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      simp [hi]
  have hd₁ := hd_spec μ₁
  have hd₂ := hd_spec μ₂
  have hd_pos : 0 < d := lt_min hd₁.1 hd₂.1
  have hd₁_le : ∀ i : Fin p₁, μ₁ i ≠ ν → d ≤ ‖μ₁ i - ν‖ :=
    fun i hi ↦ (min_le_left d₁ d₂).trans (hd₁.2 i hi)
  have hd₂_le : ∀ j : Fin p₂, μ₂ j ≠ ν → d ≤ ‖μ₂ j - ν‖ :=
    fun j hj ↦ (min_le_right d₁ d₂).trans (hd₂.2 j hj)
  let c : ℝ := d / 2
  have hc_pos : 0 < c := by positivity
  let B₁ : ℝ := c⁻¹ * ∑ t ∈ Finset.range (N + 1), c⁻¹ ^ t
  have hB₁_pos : 0 < B₁ := by
    have hsum : 1 ≤ ∑ t ∈ Finset.range (N + 1), c⁻¹ ^ t := by
      calc
        1 = c⁻¹ ^ 0 := (pow_zero _).symm
        _ ≤ ∑ t ∈ Finset.range (N + 1), c⁻¹ ^ t :=
          Finset.single_le_sum (fun t _ ↦ pow_nonneg (inv_nonneg.mpr hc_pos.le) t)
            (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    exact mul_pos (inv_pos.mpr hc_pos) (zero_lt_one.trans_le hsum)
  let c₀ : ℝ := min (1 / 2) B₁⁻¹
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (inv_pos.mpr hB₁_pos)
  let ε : ℝ :=
    min (min (c / 2) (1 / 8)) (min (c₀ / (2 * (K * 2 ^ N + 1))) (2 * (K * 2 ^ (2 * N) + 1))⁻¹)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_c : ε < c :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hc_pos))
  have hε_lt_qtr : ε < 1 / 4 :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hε_le_one : ε ≤ 1 := hε_lt_qtr.le.trans (by norm_num)
  have hε_c₀ : K * 2 ^ N * ε < c₀ := by
    have hle : ε ≤ c₀ / (2 * (K * 2 ^ N + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hden : (0 : ℝ) < 2 * (K * 2 ^ N + 1) := by positivity
    have h1 : K * 2 ^ N * ε ≤ K * 2 ^ N * (c₀ / (2 * (K * 2 ^ N + 1))) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h2 : K * 2 ^ N * (c₀ / (2 * (K * 2 ^ N + 1))) < c₀ := by
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith [show (0 : ℝ) < 2 ^ N by positivity]
    exact h1.trans_lt h2
  have hε_K2N : K * 2 ^ (2 * N) * ε < 1 := by
    have hle : ε ≤ (2 * (K * 2 ^ (2 * N) + 1))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    have hden : (0 : ℝ) < 2 * (K * 2 ^ (2 * N) + 1) := by positivity
    have h1 : K * 2 ^ (2 * N) * ε ≤ K * 2 ^ (2 * N) * (2 * (K * 2 ^ (2 * N) + 1))⁻¹ :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h2 : K * 2 ^ (2 * N) * (2 * (K * 2 ^ (2 * N) + 1))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hden]
      nlinarith [show (0 : ℝ) < 2 ^ (2 * N) by positivity]
    exact h1.trans_lt h2
  let L : ℝ := 2 ^ N * ε ^ (k + 1)
  let U : ℝ := min c₀ ((1 / 2 : ℝ) ^ N * ε ^ k)
  have hL_pos : 0 < L := by positivity
  have hKL_lt_U : K * L < U := by
    refine lt_min ?_ ?_
    · have hpow : ε ^ (k + 1) ≤ ε := by
        rw [pow_succ]
        exact mul_le_of_le_one_left hε_pos.le (pow_le_one₀ hε_pos.le hε_le_one)
      calc
        K * L = K * 2 ^ N * ε ^ (k + 1) := by dsimp [L]; ring
        _ ≤ K * 2 ^ N * ε := by gcongr
        _ < c₀ := hε_c₀
    · have h2N : (2 : ℝ) ^ N = 2 ^ (2 * N) * (1 / 2 : ℝ) ^ N := by
        have h4 : (2 : ℝ) ^ (2 * N) = 4 ^ N := by
          rw [two_mul, pow_add, ← mul_pow]
          norm_num
        rw [h4, ← mul_pow]
        norm_num
      calc
        K * L = (K * 2 ^ (2 * N) * ε) * ((1 / 2 : ℝ) ^ N * ε ^ k) := by
          dsimp [L]
          rw [pow_succ', h2N]
          ring
        _ < 1 * ((1 / 2 : ℝ) ^ N * ε ^ k) := by gcongr
        _ = (1 / 2 : ℝ) ^ N * ε ^ k := one_mul _
  have hL_lt_U : L < U := lt_of_le_of_lt (le_mul_of_one_le_left hL_pos.le hK1) hKL_lt_U
  let z : ℂ := ν - (ε : ℂ)
  have hdich₁ := jordanBlock_dichotomy r₁ μ₁ hsum₁ hr₁ hd₁_le hε_pos hε_lt_qtr hε_lt_c hL_lt_U
  have hdich₂ := jordanBlock_dichotomy r₂ μ₂ hsum₂ hr₂ hd₂_le hε_pos hε_lt_qtr hε_lt_c hL_lt_U
  have hfilt_eq :
      (Finset.univ.filter fun j : Fin N ↦
        (Matrix.toEuclideanLin (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁ - z • 1)).singularValues j ≤
          L) =
      (Finset.univ.filter fun j : Fin N ↦
        (Matrix.toEuclideanLin (Matrix.jordanNormalMatrix r₂ μ₂ hsum₂ - z • 1)).singularValues j ≤
          L) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj1
      have hlt :
          (Matrix.toEuclideanLin (Matrix.jordanNormalMatrix r₂ μ₂ hsum₂ - z • 1)).singularValues j <
            U :=
        (hcomp_21 z j).trans_lt
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hj1 hK_pos.le) hKL_lt_U)
      rcases hdich₂.1 j with hle | hge
      · exact hle
      · exact absurd hge (not_le_of_gt hlt)
    · intro hj2
      have hlt :
          (Matrix.toEuclideanLin (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁ - z • 1)).singularValues j <
            U :=
        (hcomp_12 z j).trans_lt
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hj2 hK_pos.le) hKL_lt_U)
      rcases hdich₁.1 j with hle | hge
      · exact hle
      · exact absurd hge (not_le_of_gt hlt)
  rw [← hdich₁.2, ← hdich₂.2]
  exact congrArg Finset.card hfilt_eq

/-- **Armentia–Gracia–Velasco similarity theorem**: any two square complex matrices with
super-identical pseudospectra are similar. -/
theorem HasSuperIdenticalPseudospectra.isSimilar {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (h : HasSuperIdenticalPseudospectra A B) : Matrix.IsSimilar A B := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hAB : A = B := Subsingleton.elim A B
    rw [hAB]
  obtain ⟨p₁, r₁, μ₁, hsum₁, hr₁, hsim₁⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  obtain ⟨p₂, r₂, μ₂, hsum₂, hr₂, hsim₂⟩ := Matrix.exists_isSimilar_jordanNormalMatrix B
  let J₁ := Matrix.jordanNormalMatrix r₁ μ₁ hsum₁
  let J₂ := Matrix.jordanNormalMatrix r₂ μ₂ hsum₂
  obtain ⟨P₁, hP₁⟩ := Matrix.isSimilar_iff.mp hsim₁
  obtain ⟨P₂, hP₂⟩ := Matrix.isSimilar_iff.mp hsim₂
  let C₁ : ℝ := max (‖P₁.val‖ * ‖P₁.inv‖) 1
  let C₂ : ℝ := max (‖P₂.val‖ * ‖P₂.inv‖) 1
  let K : ℝ := C₁ * C₂
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
  have hsv := (hasSuperIdenticalPseudospectra_iff_singularValues_eq A B).mp h
  have hcomp_12 : ∀ (z : ℂ) (i : Fin N),
      (Matrix.toEuclideanLin (J₁ - z • 1)).singularValues i ≤
        K * (Matrix.toEuclideanLin (J₂ - z • 1)).singularValues i :=
    fun z i ↦ singularValues_sub_smul_le_of_isSimilar P₁ P₂ hP₁ hP₂
      (fun w j ↦ congrArg (fun f : ℕ →₀ ℝ ↦ f j) (hsv w)) z i
  have hcomp_21 : ∀ (z : ℂ) (i : Fin N),
      (Matrix.toEuclideanLin (J₂ - z • 1)).singularValues i ≤
        K * (Matrix.toEuclideanLin (J₁ - z • 1)).singularValues i := by
    intro z i
    have hK' := singularValues_sub_smul_le_of_isSimilar P₂ P₁ hP₂ hP₁
      (fun w j ↦ (congrArg (fun f : ℕ →₀ ℝ ↦ f j) (hsv w)).symm) z i
    simpa only [K, C₁, C₂, mul_comm C₂ C₁] using hK'
  have hcount_gt (ν : ℂ) (k : ℕ) :
      (Finset.univ.filter fun i : Fin p₁ ↦ μ₁ i = ν ∧ k < r₁ i).card =
        (Finset.univ.filter fun j : Fin p₂ ↦ μ₂ j = ν ∧ k < r₂ j).card :=
    count_jordanBlocks_gt_eq hsum₁ hr₁ hsum₂ hr₂ hK1 hcomp_12 hcomp_21 ν k
  have hcount_succ (ν : ℂ) (k : ℕ) :
      (Finset.univ.filter fun i : Fin p₁ ↦ μ₁ i = ν ∧ r₁ i = k + 1).card =
        (Finset.univ.filter fun j : Fin p₂ ↦ μ₂ j = ν ∧ r₂ j = k + 1).card := by
    have hsplit : ∀ {p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ),
        (Finset.univ.filter fun i : Fin p ↦ μ i = ν ∧ k < r i).card =
          (Finset.univ.filter fun i : Fin p ↦ μ i = ν ∧ r i = k + 1).card +
            (Finset.univ.filter fun i : Fin p ↦ μ i = ν ∧ k + 1 < r i).card := by
      intro p r μ
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin p ↦ μ i = ν ∧ r i = k + 1)
          (Finset.univ.filter fun i : Fin p ↦ μ i = ν ∧ k + 1 < r i) := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2
        omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      by_cases hμ : μ i = ν <;> simp [hμ]
      omega
    have h1 := hcount_gt ν k
    have h2 := hcount_gt ν (k + 1)
    rw [hsplit r₁ μ₁, hsplit r₂ μ₂] at h1
    omega
  have hcard (a : ℕ × ℂ) :
      Fintype.card {i : Fin p₁ // (r₁ i, μ₁ i) = a} =
        Fintype.card {j : Fin p₂ // (r₂ j, μ₂ j) = a} := by
    rcases a with ⟨m, ν⟩
    rcases m with _ | k
    · have hempty₁ : IsEmpty {i : Fin p₁ // (r₁ i, μ₁ i) = (0, ν)} :=
        ⟨fun i ↦ Nat.ne_of_gt (hr₁ i.1) (congrArg Prod.fst i.2)⟩
      have hempty₂ : IsEmpty {j : Fin p₂ // (r₂ j, μ₂ j) = (0, ν)} :=
        ⟨fun j ↦ Nat.ne_of_gt (hr₂ j.1) (congrArg Prod.fst j.2)⟩
      rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
    · simp only [Fintype.card_subtype, Prod.mk.injEq, and_comm]
      exact hcount_succ ν k
  let e : Fin p₁ ≃ Fin p₂ := Equiv.ofFiberEquiv fun a ↦ Fintype.equivOfCardEq (hcard a)
  have he : ∀ i : Fin p₁, r₂ (e i) = r₁ i ∧ μ₂ (e i) = μ₁ i := by
    intro i
    have hfib := Equiv.ofFiberEquiv_map (f := fun i : Fin p₁ ↦ (r₁ i, μ₁ i))
      (g := fun j : Fin p₂ ↦ (r₂ j, μ₂ j))
      (fun a ↦ Fintype.equivOfCardEq (hcard a)) i
    exact ⟨congrArg Prod.fst hfib, congrArg Prod.snd hfib⟩
  have hJ : Matrix.IsSimilar J₁ J₂ :=
    (Matrix.isSimilar_jordanNormalMatrix_iff_exists_equiv hsum₁ hsum₂ hr₁ hr₂).mpr ⟨e, he⟩
  exact hsim₁.trans (hJ.trans hsim₂.symm)

end MatrixSimilarity

end Papers.arxiv_2109_14472
