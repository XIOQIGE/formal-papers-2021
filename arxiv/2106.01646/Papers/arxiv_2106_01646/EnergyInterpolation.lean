module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2106_01646.EnergySpaces

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Hilbert Spectral Interpolation and Inf-Sup Stability of the Single-Layer Operator

This module formalizes the Hilbert-space `\theta = 1/2` spectral interpolation theorem, the
topological linear isomorphism `V : [H^{1/2}_{,0}(\Sigma)]' \simeq_L H^{1/2}_{0,}(\Sigma)`
(Section 2, Eq. 2.11, lines 550–552), and the inf-sup stability estimate (``,
Eq. 2.12, lines 562–567) from Steinbach, Urzúa-Torres, and Zank (`arXiv:2106.01646v1`).

## Main declarations

* `Papers.arxiv_2106_01646.opNorm_half_interp_le`: Hilbert-space `\theta = 1/2` spectral
  interpolation inequality `‖D^{1/2} M D^{-1/2}‖ \le \sqrt{C_0 C_1}`.
* `Papers.arxiv_2106_01646.halfIntCosBasis_repr_shiftDelayCLM_halfIntCosLp`: basis
  frequency-conjugation identity for the causal time-delay shift `S_L`.
* `Papers.arxiv_2106_01646.sigmaSinBasis`: interleaved orthonormal Hilbert basis of
  `L^2(\Sigma)`.
* `Papers.arxiv_2106_01646.shiftDelayHHalfLeftCLM`,
  `Papers.arxiv_2106_01646.dtSingleLayerHHalfOp`,
  `Papers.arxiv_2106_01646.offDiagShiftHHalfOp`,
  `Papers.arxiv_2106_01646.dtSingleLayerHHalfCLE`: boundedness and Neumann-series invertibility
  of `\partial_t V` on `H^{1/2}_{0,}(\Sigma)`.
* `Papers.arxiv_2106_01646.singleLayerEnergyCLE`,
  `Papers.arxiv_2106_01646.inf_sup_singleLayerEnergy`: isomorphism
  `V : [H^{1/2}_{,0}(\Sigma)]' \simeq_L H^{1/2}_{0,}(\Sigma)` and inf-sup stability
  ``.

## Source correspondence

* `paper.tex`, Section 2 (`lines 547–576`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real InnerProductSpace Interval Topology Matrix

namespace Papers.arxiv_2106_01646

/-! ### 1. Finite-Dimensional and Hilbert-Space `\theta = 1/2` Spectral Interpolation -/

section HilbertInterpolation

private lemma matrix_half_interp_opNorm_sq_le {N : ℕ} (d : Fin N → ℝ) (hd : ∀ i, 0 < d i)
    (M : Matrix (Fin N) (Fin N) ℝ) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (_hC₁ : 0 ≤ C₁)
    (hM₀ : ∀ x : EuclideanSpace ℝ (Fin N), ‖M.toEuclideanLin x‖ ≤ C₀ * ‖x‖)
    (hM₁ : ∀ x : EuclideanSpace ℝ (Fin N),
      ‖(Matrix.diagonal d * M * Matrix.diagonal (fun i ↦ (d i)⁻¹)).toEuclideanLin x‖ ≤
        C₁ * ‖x‖)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖(Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * M *
      Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)).toEuclideanLin x‖ ^ 2 ≤
      C₀ * C₁ * ‖x‖ ^ 2 := by
  by_cases hN : N = 0
  · subst hN; simp [Subsingleton.elim x 0]
  · let Dhalf : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (d i))
    let DinvHalf : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)
    let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal d
    let Dinv : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun i ↦ (d i)⁻¹)
    let X : Matrix (Fin N) (Fin N) ℝ := Dhalf * M * DinvHalf
    let A : Matrix (Fin N) (Fin N) ℝ := Xᵀ * X
    have hA : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [A, Matrix.transpose_mul]
    let b := hA.eigenvectorBasis
    have hXsq : ‖X.toEuclideanLin x‖ ^ 2 = ∑ i : Fin N, hA.eigenvalues i * (b.repr x i) ^ 2 := by
      have h1 : ‖X.toEuclideanLin x‖ ^ 2 = ⟪x, A.toEuclideanLin x⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, Matrix.toLpLin_apply 2 2, Matrix.toLpLin_apply 2 2,
          EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, A, Matrix.dotProduct_mulVec]
        rw [← Matrix.transpose_transpose X, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
          Matrix.transpose_transpose]
      rw [h1, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      congr 1 with i
      have heig : A.toEuclideanLin (b i) = (hA.eigenvalues i : ℝ) • b i := by
        apply WithLp.ofLp_injective (p := 2)
        rw [Matrix.toLpLin_apply 2 2, WithLp.ofLp_toLp, WithLp.ofLp_smul]
        exact Matrix.IsHermitian.mulVec_eigenvectorBasis hA i
      have hcoord : b.repr (A.toEuclideanLin x) i = hA.eigenvalues i * b.repr x i := by
        have hAT : Aᵀ = A := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
        simp only [OrthonormalBasis.repr_apply_apply, ← real_inner_smul_left, ← heig]
        rw [Matrix.toLpLin_apply 2 2, Matrix.toLpLin_apply 2 2,
          EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, Matrix.dotProduct_mulVec]
        rw [← Matrix.vecMul_transpose, hAT]
      simp only [hcoord]; ring
    have heig_le : ∀ i : Fin N, hA.eigenvalues i ≤ C₀ * C₁ := by
      intro i
      let v : EuclideanSpace ℝ (Fin N) := b i
      have hv_ne : v ≠ 0 := b.orthonormal.ne_zero i
      have hv_eig : A.mulVec v.ofLp = (hA.eigenvalues i) • v.ofLp :=
        Matrix.IsHermitian.mulVec_eigenvectorBasis hA i
      let w : EuclideanSpace ℝ (Fin N) := DinvHalf.toEuclideanLin v
      have hDhalf_w : Dhalf.mulVec w.ofLp = v.ofLp := by
        dsimp only [w]
        rw [Matrix.toLpLin_apply 2 2, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
        have hid : Dhalf * DinvHalf = 1 := by
          ext r c
          simp only [Dhalf, DinvHalf, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
          by_cases hrc : r = c
          · subst hrc; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd r)).ne']
          · simp [hrc]
        rw [hid, Matrix.one_mulVec]
      have hD_w : D.mulVec w.ofLp = Dhalf.mulVec v.ofLp := by
        dsimp only [w]
        rw [Matrix.toLpLin_apply 2 2, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
        congr 1; ext r c
        simp only [D, DinvHalf, Dhalf, Matrix.diagonal_mul_diagonal]
        by_cases hrc : r = c
        · subst hrc; simp only [Matrix.diagonal_apply_eq]
          have hsq : Real.sqrt (d r) * Real.sqrt (d r) = d r := Real.mul_self_sqrt (hd r).le
          field_simp [(Real.sqrt_pos.mpr (hd r)).ne']
          linarith
        · simp [hrc]
      have hDw_ne : D.toEuclideanLin w ≠ 0 := by
        intro h0
        have h0' : Dhalf.mulVec v.ofLp = 0 := by
          rw [← hD_w]; exact congr_arg WithLp.ofLp h0
        have hv0 : v.ofLp = 0 := by
          have hid : DinvHalf * Dhalf = 1 := by
            ext r c
            simp only [Dhalf, DinvHalf, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
            by_cases hrc : r = c
            · subst hrc; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd r)).ne']
            · simp [hrc]
          calc v.ofLp = (DinvHalf * Dhalf).mulVec v.ofLp := by rw [hid, Matrix.one_mulVec]
            _ = DinvHalf.mulVec (Dhalf.mulVec v.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [h0', Matrix.mulVec_zero]
        exact hv_ne ((WithLp.ofLp_injective (p := 2)) hv0)
      have hkey : Mᵀ.mulVec (D.mulVec (M.mulVec w.ofLp)) =
          (hA.eigenvalues i) • (D.mulVec w.ofLp) := by
        have hX_w : X.mulVec v.ofLp = Dhalf.mulVec (M.mulVec w.ofLp) := by
          dsimp [X]
          rw [Matrix.mul_assoc Dhalf M DinvHalf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rfl
        have hXT : Xᵀ = DinvHalf * Mᵀ * Dhalf := by
          dsimp [X, Dhalf, DinvHalf]
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.diagonal_transpose, Matrix.mul_assoc]
        have hA_eq : Dhalf.mulVec (A.mulVec v.ofLp) =
            Mᵀ.mulVec (D.mulVec (M.mulVec w.ofLp)) := by
          dsimp [A]
          rw [← Matrix.mulVec_mulVec, hX_w, hXT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have hDhDh : Dhalf * Dhalf = D := by
            ext r c
            simp only [Dhalf, D, Matrix.diagonal_mul_diagonal]
            by_cases hrc : r = c
            · subst hrc; simp [Real.mul_self_sqrt (hd r).le]
            · simp [hrc]
          have hDhDi : Dhalf * DinvHalf = 1 := by
            ext r c
            simp only [Dhalf, DinvHalf, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
            by_cases hrc : r = c
            · subst hrc; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd r)).ne']
            · simp [hrc]
          have h1 : Dhalf.mulVec (Dhalf.mulVec (M.mulVec w.ofLp)) = D.mulVec (M.mulVec w.ofLp) := by
            rw [Matrix.mulVec_mulVec, hDhDh]
          have h2 : Dhalf.mulVec (DinvHalf.mulVec (Mᵀ.mulVec (D.mulVec (M.mulVec w.ofLp)))) =
              Mᵀ.mulVec (D.mulVec (M.mulVec w.ofLp)) := by
            rw [Matrix.mulVec_mulVec, hDhDi, Matrix.one_mulVec]
          rw [h1, h2]
        rw [← hA_eq, hv_eig, Matrix.mulVec_smul, hD_w]
      have hMT : ∀ z : EuclideanSpace ℝ (Fin N), ‖Mᵀ.toEuclideanLin z‖ ≤ C₀ * ‖z‖ := by
        intro z
        set y : EuclideanSpace ℝ (Fin N) := Mᵀ.toEuclideanLin z
        by_cases hy : y = 0
        · simp [hy, mul_nonneg hC₀ (norm_nonneg z)]
        · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
          have hinner : ⟪y, y⟫_ℝ = ⟪z, M.toEuclideanLin y⟫_ℝ := by
            simp only [y, Matrix.toLpLin_apply 2 2, EuclideanSpace.inner_eq_star_dotProduct,
              star_trivial, Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]
          have hsq : ‖y‖ ^ 2 ≤ (C₀ * ‖z‖) * ‖y‖ := by
            rw [← real_inner_self_eq_norm_sq, hinner]
            calc ⟪z, M.toEuclideanLin y⟫_ℝ
                ≤ ‖z‖ * ‖M.toEuclideanLin y‖ := real_inner_le_norm _ _
              _ ≤ ‖z‖ * (C₀ * ‖y‖) := mul_le_mul_of_nonneg_left (hM₀ y) (norm_nonneg z)
              _ = (C₀ * ‖z‖) * ‖y‖ := by ring
          nlinarith
      let u : EuclideanSpace ℝ (Fin N) := D.toEuclideanLin w
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hDw_ne
      have hDMw : D.toEuclideanLin (M.toEuclideanLin w) = (D * M * Dinv).toEuclideanLin u := by
        apply WithLp.ofLp_injective (p := 2)
        dsimp only [u]
        rw [Matrix.toLpLin_apply 2 2, Matrix.toLpLin_apply 2 2, Matrix.toLpLin_apply 2 2,
          Matrix.toLpLin_apply 2 2]
        simp only [Matrix.mul_assoc D M Dinv, ← Matrix.mulVec_mulVec]
        have hid : Dinv * D = 1 := by
          ext r c
          simp only [Dinv, D, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
          by_cases hrc : r = c
          · subst hrc; simp [inv_mul_cancel₀ (hd r).ne']
          · simp [hrc]
        have h1 : Dinv *ᵥ (D *ᵥ w.ofLp) = w.ofLp := by
          rw [Matrix.mulVec_mulVec, hid, Matrix.one_mulVec]
        rw [h1]
      have heig_nonneg : 0 ≤ hA.eigenvalues i := by
        have hquad_bi : 0 ≤ ⟪b i, A.toEuclideanLin (b i)⟫_ℝ := by
          rw [Matrix.toLpLin_apply 2 2, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, A]
          rw [dotProduct_comm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose]
          have hdot : dotProduct (X.mulVec (b i).ofLp) (X.mulVec (b i).ofLp) =
              ‖X.toEuclideanLin (b i)‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, Matrix.toLpLin_apply 2 2,
              EuclideanSpace.inner_eq_star_dotProduct]
            simp
          rw [hdot]
          exact sq_nonneg _
        have heig_bi : ⟪b i, A.toEuclideanLin (b i)⟫_ℝ = hA.eigenvalues i := by
          have he : A.toEuclideanLin (b i) = (hA.eigenvalues i : ℝ) • b i := by
            apply WithLp.ofLp_injective (p := 2)
            rw [Matrix.toLpLin_apply 2 2, WithLp.ofLp_toLp, WithLp.ofLp_smul]
            exact Matrix.IsHermitian.mulVec_eigenvectorBasis hA i
          rw [he, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
            mul_one]
        linarith
      have hbound_u : hA.eigenvalues i * ‖u‖ ≤ (C₀ * C₁) * ‖u‖ := by
        have hnorm_key : ‖Mᵀ.toEuclideanLin (D.toEuclideanLin (M.toEuclideanLin w))‖ =
            hA.eigenvalues i * ‖u‖ := by
          have heq : Mᵀ.toEuclideanLin (D.toEuclideanLin (M.toEuclideanLin w)) =
              (hA.eigenvalues i) • u := by
            apply WithLp.ofLp_injective (p := 2)
            dsimp only [u]
            rw [Matrix.toLpLin_apply 2 2, Matrix.toLpLin_apply 2 2, Matrix.toLpLin_apply 2 2,
              Matrix.toLpLin_apply 2 2, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
              WithLp.ofLp_toLp, WithLp.ofLp_smul, WithLp.ofLp_toLp, hkey]
          rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg heig_nonneg]
        calc hA.eigenvalues i * ‖u‖
            = ‖Mᵀ.toEuclideanLin (D.toEuclideanLin (M.toEuclideanLin w))‖ := hnorm_key.symm
          _ ≤ C₀ * ‖D.toEuclideanLin (M.toEuclideanLin w)‖ := hMT _
          _ = C₀ * ‖(D * M * Dinv).toEuclideanLin u‖ := by rw [hDMw]
          _ ≤ C₀ * (C₁ * ‖u‖) := mul_le_mul_of_nonneg_left (hM₁ u) hC₀
          _ = (C₀ * C₁) * ‖u‖ := by ring
      exact le_of_mul_le_mul_right hbound_u hu_pos
    rw [hXsq, ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (heig_le i) (sq_nonneg _)

private noncomputable def finProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (N : ℕ) (x : H) : H :=
  ∑ k ∈ Finset.range N, b.repr x k • b k

private lemma repr_finProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (N : ℕ) (x : H) (k : ℕ) :
    b.repr (finProj b N x) k = if k < N then b.repr x k else 0 := by
  dsimp [finProj]
  rw [map_sum]
  simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, HilbertBasis.repr_self, lp.single_apply]
  by_cases hk : k < N
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
    simp [hjk]

private lemma norm_finProj_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (N : ℕ) (x : H) :
    ‖finProj b N x‖ ^ 2 = ∑ k ∈ Finset.range N, (b.repr x k) ^ 2 := by
  rw [← b.repr.norm_map, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  have hterm : (fun k : ℕ ↦ ⟪b.repr (finProj b N x) k, b.repr (finProj b N x) k⟫_ℝ) =
      fun k : ℕ ↦ if k < N then (b.repr x k) ^ 2 else 0 := by
    ext k
    simp only [RCLike.inner_apply, conj_trivial, repr_finProj]
    split_ifs <;> ring
  rw [hterm, tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < N := Finset.mem_range.mp hk
    simp [hk']
  · intro k hk
    have hk' : ¬ (k < N) := Finset.mem_range.not.mp hk
    simp [hk']

private lemma norm_finProj_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (N : ℕ) (x : H) :
    ‖finProj b N x‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_finProj_sq, ← b.repr.norm_map, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  have hsum : Summable (fun k : ℕ ↦ ⟪b.repr x k, b.repr x k⟫_ℝ) := by
    have h := Memℓp.summable (by norm_num) (lp.memℓp (b.repr x))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
    refine h.congr fun k ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, sq]
  calc ∑ k ∈ Finset.range N, (b.repr x k) ^ 2
      = ∑ k ∈ Finset.range N, ⟪b.repr x k, b.repr x k⟫_ℝ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial, sq]
    _ ≤ ∑' k : ℕ, ⟪b.repr x k, b.repr x k⟫_ℝ :=
          hsum.sum_le_tsum (Finset.range N) fun k _ ↦ by
            simp only [RCLike.inner_apply, conj_trivial]; exact mul_self_nonneg _

private lemma norm_finSpan_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    ‖∑ c : Fin N, z.ofLp c • b c.1‖ = ‖z‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← b.repr.norm_map, ← real_inner_self_eq_norm_sq,
    lp.inner_eq_tsum]
  have hcoord : ∀ k : ℕ, b.repr (∑ c : Fin N, z.ofLp c • b c.1) k =
      if hk : k < N then z.ofLp ⟨k, hk⟩ else 0 := by
    intro k
    rw [map_sum]
    simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, HilbertBasis.repr_self, lp.single_apply]
    by_cases hk : k < N
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro c _ hck; simp [show c.1 ≠ k from fun h ↦ hck (Fin.ext h)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hne : c.1 ≠ k := by omega
      simp [hne]
  have hterm : (fun k : ℕ ↦ ⟪b.repr (∑ c : Fin N, z.ofLp c • b c.1) k,
      b.repr (∑ c : Fin N, z.ofLp c • b c.1) k⟫_ℝ) =
      fun k : ℕ ↦ if hk : k < N then (z.ofLp ⟨k, hk⟩) ^ 2 else 0 := by
    ext k
    simp only [RCLike.inner_apply, conj_trivial, hcoord]
    split_ifs <;> ring
  rw [hterm, tsum_eq_sum (s := Finset.range N)]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [c.2, sq]
  · intro k hk
    have hk' : ¬ (k < N) := Finset.mem_range.not.mp hk
    simp [hk']

private lemma finMatrix_norm_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (M : H →L[ℝ] H) {N : ℕ}
    (z : EuclideanSpace ℝ (Fin N)) :
    ‖(Matrix.of fun r c : Fin N ↦ b.repr (M (b c.1)) r.1).toEuclideanLin z‖ =
      ‖finProj b N (M (∑ c : Fin N, z.ofLp c • b c.1))‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq, norm_finProj_sq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcoord :
      ((Matrix.of fun r c : Fin N ↦ b.repr (M (b c.1)) r.1).toEuclideanLin z).ofLp r =
        b.repr (M (∑ c : Fin N, z.ofLp c • b c.1)) r.1 := by
    rw [Matrix.toLpLin_apply 2 2, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, map_sum,
      map_sum]
    simp only [Matrix.of_apply, lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  rw [hcoord, Real.norm_eq_abs, sq_abs]

private lemma tendsto_finProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (x : H) :
    Tendsto (fun N ↦ finProj b N x) atTop (𝓝 x) :=
  (b.hasSum_repr x).tendsto_sum_nat

/-- **Hilbert-space `\theta = 1/2` spectral interpolation inequality**: if `M, Mconj : H \to_L H`
satisfy `‖M‖ \le C_0`, `‖Mconj‖ \le C_1`, and `Mconj = D M D^{-1}` in an orthonormal Hilbert basis
`(b_k)_{k \in \mathbb{N}}` with positive weights `(d_k)_{k \in \mathbb{N}}`, then
`‖D^{1/2} M D^{-1/2}‖ \le \sqrt{C_0 C_1}`. -/
theorem opNorm_half_interp_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (d : ℕ → ℝ) (hd : ∀ k, 0 < d k)
    (Dhalf DinvHalf M Mconj : H →L[ℝ] H)
    (hDhalf : ∀ x k, b.repr (Dhalf x) k = Real.sqrt (d k) * b.repr x k)
    (hDinvHalf : ∀ x k, b.repr (DinvHalf x) k = (Real.sqrt (d k))⁻¹ * b.repr x k)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM₀ : ‖M‖ ≤ C₀) (hM₁ : ‖Mconj‖ ≤ C₁)
    (hconj : ∀ k l : ℕ, b.repr (Mconj (b l)) k = d k * (d l)⁻¹ * b.repr (M (b l)) k) :
    ‖Dhalf.comp (M.comp DinvHalf)‖ ≤ Real.sqrt (C₀ * C₁) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  let T : H →L[ℝ] H := Dhalf.comp (M.comp DinvHalf)
  have hN_bound : ∀ N : ℕ, ‖finProj b N (T (finProj b N x))‖ ≤ Real.sqrt (C₀ * C₁) * ‖x‖ := by
    intro N
    let dN : Fin N → ℝ := fun i ↦ d i.1
    let MN : Matrix (Fin N) (Fin N) ℝ := fun r c ↦ b.repr (M (b c.1)) r.1
    let xN : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i : Fin N ↦ b.repr x i.1)
    have hxN_norm : ‖xN‖ = ‖finProj b N x‖ := by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      rw [EuclideanSpace.norm_sq_eq, norm_finProj_sq, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [xN, sq]
    have hMN₀ : ∀ z : EuclideanSpace ℝ (Fin N), ‖MN.toEuclideanLin z‖ ≤ C₀ * ‖z‖ := by
      intro z
      change ‖(Matrix.of fun r c : Fin N ↦ b.repr (M (b c.1)) r.1).toEuclideanLin z‖ ≤ C₀ * ‖z‖
      rw [finMatrix_norm_eq]
      calc ‖finProj b N (M (∑ c : Fin N, z.ofLp c • b c.1))‖
          ≤ ‖M (∑ c : Fin N, z.ofLp c • b c.1)‖ := norm_finProj_le b N _
        _ ≤ C₀ * ‖∑ c : Fin N, z.ofLp c • b c.1‖ :=
            (M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM₀ (norm_nonneg _))
        _ = C₀ * ‖z‖ := by rw [norm_finSpan_eq]
    have hMN₁ : ∀ z : EuclideanSpace ℝ (Fin N),
        ‖(Matrix.diagonal dN * MN * Matrix.diagonal (fun i ↦ (dN i)⁻¹)).toEuclideanLin z‖ ≤
          C₁ * ‖z‖ := by
      intro z
      let MC : Matrix (Fin N) (Fin N) ℝ := fun r c ↦ b.repr (Mconj (b c.1)) r.1
      have hmat : Matrix.diagonal dN * MN * Matrix.diagonal (fun i ↦ (dN i)⁻¹) = MC := by
        ext r c
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_eq_single r]
        · simp [dN, MN, MC, hconj r.1 c.1]; ring
        · intro j _ hjr; simp [Ne.symm hjr]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot
      rw [hmat]
      change ‖(Matrix.of fun r c : Fin N ↦ b.repr (Mconj (b c.1)) r.1).toEuclideanLin z‖ ≤ C₁ * ‖z‖
      rw [finMatrix_norm_eq]
      calc ‖finProj b N (Mconj (∑ c : Fin N, z.ofLp c • b c.1))‖
          ≤ ‖Mconj (∑ c : Fin N, z.ofLp c • b c.1)‖ := norm_finProj_le b N _
        _ ≤ C₁ * ‖∑ c : Fin N, z.ofLp c • b c.1‖ :=
            (Mconj.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM₁ (norm_nonneg _))
        _ = C₁ * ‖z‖ := by rw [norm_finSpan_eq]
    have hX_norm : ‖(Matrix.diagonal (fun i ↦ Real.sqrt (dN i)) * MN *
        Matrix.diagonal (fun i ↦ (Real.sqrt (dN i))⁻¹)).toEuclideanLin xN‖ =
        ‖finProj b N (T (finProj b N x))‖ := by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      rw [EuclideanSpace.norm_sq_eq, norm_finProj_sq, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hproj_eq : finProj b N x = ∑ c : Fin N, xN.ofLp c • b c.1 := by
        dsimp [finProj, xN]
        rw [← Fin.sum_univ_eq_sum_range]
      rw [Matrix.toLpLin_apply 2 2, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, hproj_eq]
      have hcoord : b.repr (T (∑ c : Fin N, xN.ofLp c • b c.1)) r.1 =
          ∑ c : Fin N, (Matrix.diagonal (fun i ↦ Real.sqrt (dN i)) * MN *
            Matrix.diagonal (fun i ↦ (Real.sqrt (dN i))⁻¹)) r c * xN.ofLp c := by
        simp only [T, ContinuousLinearMap.comp_apply, hDhalf, map_sum,
          lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hDinv_eq : DinvHalf (b c.1) = (Real.sqrt (d c.1))⁻¹ • b c.1 := by
          apply b.repr.injective; ext k
          rw [hDinvHalf, map_smul, lp.coeFn_smul, Pi.smul_apply, HilbertBasis.repr_self,
            lp.single_apply, smul_eq_mul]
          by_cases hkc : c.1 = k
          · subst hkc; simp
          · simp [hkc]
        rw [hDinv_eq, map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.sum_eq_single r]
        · simp [dN, MN]; ring
        · intro j _ hjr; simp [Ne.symm hjr]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot
      rw [hcoord, Real.norm_eq_abs, sq_abs]
    have hmat_sq := matrix_half_interp_opNorm_sq_le dN (fun i ↦ hd i.1) MN hC₀ hC₁ hMN₀ hMN₁ xN
    rw [hX_norm, hxN_norm] at hmat_sq
    have hsq2 : ‖finProj b N (T (finProj b N x))‖ ^ 2 ≤ (Real.sqrt (C₀ * C₁) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hC₀ hC₁)]
      exact hmat_sq.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_finProj_le b N x) 2) (mul_nonneg hC₀ hC₁))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) two_ne_zero).mp hsq2
  have htend_in : Tendsto (fun N ↦ T (finProj b N x)) atTop (𝓝 (T x)) :=
    T.continuous.tendsto x |>.comp (tendsto_finProj b x)
  have htend_full : Tendsto (fun N ↦ finProj b N (T (finProj b N x))) atTop (𝓝 (T x)) := by
    rw [Metric.tendsto_atTop] at htend_in ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := htend_in (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_finProj b (T x)) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    simp only [dist_eq_norm] at hN₁ hN₂ ⊢
    have htri : finProj b N (T (finProj b N x)) - T x =
        finProj b N (T (finProj b N x) - T x) + (finProj b N (T x) - T x) := by
      have hsub : finProj b N (T (finProj b N x) - T x) =
          finProj b N (T (finProj b N x)) - finProj b N (T x) := by
        unfold finProj
        simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [hsub]
      abel
    calc ‖finProj b N (T (finProj b N x)) - T x‖
        ≤ ‖finProj b N (T (finProj b N x) - T x)‖ + ‖finProj b N (T x) - T x‖ := by
          rw [htri]; exact norm_add_le _ _
      _ ≤ ‖T (finProj b N x) - T x‖ + ‖finProj b N (T x) - T x‖ :=
          add_le_add_left (norm_finProj_le b N _) _
      _ < ε / 2 + ε / 2 := add_lt_add (hN₁ N (le_of_max_le_left hN)) (hN₂ N (le_of_max_le_right hN))
      _ = ε := add_halves ε
  exact le_of_tendsto' (continuous_norm.tendsto _ |>.comp htend_full) hN_bound

end HilbertInterpolation

/-! ### 2. Energy-Space Continuity and Invertibility of `V` (``) -/

section SingleLayerEnergy

private lemma volterraL2_eq_volterraIntCLM_local {T : ℝ} (hT : 0 < T) (w : L2Interval T) :
    volterraL2 hT w = volterraIntCLM hT w := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_volterraL2 hT w, coeFn_volterraIntCLM hT w] with t ht1 ht2
  rw [ht1, ht2]

/-- Basis frequency-conjugation relation for `shiftDelayCLM`:
`⟨c_k, S_L c_l⟩ = \omega_k(T) \omega_l(T)^{-1} ⟨s_k, S_L s_l⟩`. -/
theorem halfIntCosBasis_repr_shiftDelayCLM_halfIntCosLp {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (k l : ℕ) :
    (halfIntCosBasis hT).repr (shiftDelayCLM hL hT (halfIntCosLp hT l)) k =
      halfIntFreq T k * (halfIntFreq T l)⁻¹ *
        (halfIntSinBasis hT).repr (shiftDelayCLM hL hT (halfIntSinLp hT l)) k := by
  have hvol : (halfIntFreq T l) • volterraL2 hT (halfIntCosLp hT l) = halfIntSinLp hT l := by
    rw [volterraL2_eq_volterraIntCLM_local hT, volterraIntCLM_halfIntCosLp, smul_smul,
      mul_inv_cancel₀ (halfIntFreq_ne_zero hT l), one_smul]
  have hcomm := DFunLike.congr_fun (shiftDelayCLM_comp_volterraL2 hL hT) (halfIntCosLp hT l)
  simp only [ContinuousLinearMap.comp_apply] at hcomm
  have hsin_img : shiftDelayCLM hL hT (halfIntSinLp hT l) =
      (halfIntFreq T l) • volterraIntCLM hT (shiftDelayCLM hL hT (halfIntCosLp hT l)) := by
    rw [← hvol, map_smul, hcomm, volterraL2_eq_volterraIntCLM_local hT]
  rw [hsin_img, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    halfIntSinBasis_repr_volterraIntCLM]
  field_simp [(halfIntFreq_pos hT k).ne', (halfIntFreq_pos hT l).ne']

/-- Interleaved Hilbert basis of `L^2(\Sigma)` built from `(s_k, 0)` and `(0, s_k)`. -/
def sigmaSinBasis {T : ℝ} (hT : 0 < T) : HilbertBasis ℕ ℝ (L2Sigma T) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun m : ℕ ↦
      if m % 2 = 0 then
        WithLp.toLp 2 (halfIntSinLp hT (m / 2), 0)
      else
        WithLp.toLp 2 (0, halfIntSinLp hT (m / 2)))
    (by
      rw [orthonormal_iff_ite]
      intro i j
      by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
      · simp only [hi, hj, ↓reduceIte, inner_l2Sigma, inner_zero_left, add_zero,
          inner_halfIntSinLp]
        by_cases hij : i = j
        · subst hij; simp
        · have hdiv : i / 2 ≠ j / 2 := by omega
          simp [hij, hdiv]
      · simp only [hi, hj, ↓reduceIte, inner_l2Sigma, inner_zero_left,
          inner_zero_right, add_zero]
        have hij : i ≠ j := by omega
        simp [hij]
      · simp only [hi, hj, ↓reduceIte, inner_l2Sigma, inner_zero_left,
          inner_zero_right, zero_add]
        have hij : i ≠ j := by omega
        simp [hij]
      · simp only [hi, hj, ↓reduceIte, inner_l2Sigma, inner_zero_left, zero_add,
          inner_halfIntSinLp]
        by_cases hij : i = j
        · subst hij; simp
        · have hdiv : i / 2 ≠ j / 2 := by omega
          simp [hij, hdiv])
    (by
      rw [Submodule.eq_bot_iff]
      intro u hu
      rw [Submodule.mem_orthogonal] at hu
      apply WithLp.ofLp_injective (p := 2)
      refine Prod.ext ?_ ?_
      · apply (halfIntSinBasis hT).repr.injective; ext k
        have hk := hu (if (2 * k) % 2 = 0 then WithLp.toLp 2 (halfIntSinLp hT ((2 * k) / 2), 0)
          else WithLp.toLp 2 (0, halfIntSinLp hT ((2 * k) / 2)))
          (Submodule.subset_span ⟨2 * k, rfl⟩)
        have hev : (2 * k) % 2 = 0 := by omega
        have hdiv : (2 * k) / 2 = k := by omega
        simp only [hev, hdiv, ↓reduceIte, inner_l2Sigma, inner_zero_left, add_zero] at hk
        rw [HilbertBasis.repr_apply_apply, halfIntSinBasis_apply, hk]
        simp
      · apply (halfIntSinBasis hT).repr.injective; ext k
        have hk := hu (if (2 * k + 1) % 2 = 0 then
          WithLp.toLp 2 (halfIntSinLp hT ((2 * k + 1) / 2), 0)
          else WithLp.toLp 2 (0, halfIntSinLp hT ((2 * k + 1) / 2)))
          (Submodule.subset_span ⟨2 * k + 1, rfl⟩)
        have hodd : ¬ ((2 * k + 1) % 2 = 0) := by omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp only [hodd, hdiv, ↓reduceIte, inner_l2Sigma, inner_zero_left, zero_add] at hk
        rw [HilbertBasis.repr_apply_apply, halfIntSinBasis_apply, hk]
        simp)

/-- Operator norm bound `‖\partial_t V‖_{L^2(\Sigma) \to L^2(\Sigma)} \le 1`. -/
theorem norm_dtSingleLayerOp_le_one {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ‖dtSingleLayerOp hL hT‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_l2Sigma (dtSingleLayerOp hL hT w), norm_sq_l2Sigma w]
  have hf1 : (WithLp.ofLp (dtSingleLayerOp hL hT w)).1 = WithLp.fst (dtSingleLayerOp hL hT w) := rfl
  have hf2 : (WithLp.ofLp (dtSingleLayerOp hL hT w)).2 = WithLp.snd (dtSingleLayerOp hL hT w) := rfl
  rw [hf1, hf2, dtSingleLayerOp_fst, dtSingleLayerOp_snd]
  set w₀ := (WithLp.ofLp w).1
  set wL := (WithLp.ofLp w).2
  have h1 : ‖(1 / 2 : ℝ) • (w₀ + shiftDelayCLM hL hT wL)‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖w₀‖ ^ 2 + ‖wL‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), mul_pow]
    have htri : ‖w₀ + shiftDelayCLM hL hT wL‖ ≤ ‖w₀‖ + ‖wL‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_shiftDelayCLM_apply_le hL hT wL) _)
    have hsq : ‖w₀ + shiftDelayCLM hL hT wL‖ ^ 2 ≤ (‖w₀‖ + ‖wL‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖w₀‖ - ‖wL‖)]
  have h2 : ‖(1 / 2 : ℝ) • (shiftDelayCLM hL hT w₀ + wL)‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖w₀‖ ^ 2 + ‖wL‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), mul_pow]
    have htri : ‖shiftDelayCLM hL hT w₀ + wL‖ ≤ ‖w₀‖ + ‖wL‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_shiftDelayCLM_apply_le hL hT w₀) _)
    have hsq : ‖shiftDelayCLM hL hT w₀ + wL‖ ^ 2 ≤ (‖w₀‖ + ‖wL‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖w₀‖ - ‖wL‖)]
  change ‖(1 / 2 : ℝ) • (w₀ + shiftDelayCLM hL hT wL)‖ ^ 2 +
    ‖(1 / 2 : ℝ) • (shiftDelayCLM hL hT w₀ + wL)‖ ^ 2 ≤ ‖w₀‖ ^ 2 + ‖wL‖ ^ 2
  linarith

/-- Operator norm bound `‖(\partial_t V)^{-1}‖_{L^2(\Sigma) \to L^2(\Sigma)} \le
\sin^{-2}(\pi / (2(n + 1)))`. -/
theorem norm_dtSingleLayerCLE_symm_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ‖(dtSingleLayerCLE hL hT).symm.toContinuousLinearMap‖ ≤
      (Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2)⁻¹ := by
  let α := Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2
  have hα : 0 < α := sin_sq_aimi_pos hL hT
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le) fun y ↦ ?_
  set x := (dtSingleLayerCLE hL hT).symm y
  have hy : dtSingleLayerOp hL hT x = y := by
    rw [← dtSingleLayerCLE_apply hL hT x, (dtSingleLayerCLE hL hT).apply_symm_apply]
  have hcoer : α * ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
    calc α * ‖x‖ ^ 2 ≤ energeticForm hL hT x x := theorem_aimi_ellipticity hL hT x
      _ = ⟪x, y⟫_ℝ := by rw [energeticForm_apply, hy]
      _ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ = ‖y‖ * ‖x‖ := mul_comm _ _
  by_cases hx : x = 0
  · change ‖x‖ ≤ _; rw [hx, norm_zero]; positivity
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hx_le : α * ‖x‖ ≤ ‖y‖ := by nlinarith
    rw [inv_mul_eq_div, le_div_iff₀' hα]
    exact hx_le

private lemma shiftDelayHHalf_coeff_bound {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u : HHalfLeftZero hT) :
    Summable (fun k : ℕ ↦ (Real.sqrt (halfIntFreq T k) *
      (halfIntSinBasis hT).repr (shiftDelayCLM hL hT u.val) k) ^ 2) ∧
    (∑' k : ℕ, (Real.sqrt (halfIntFreq T k) *
      (halfIntSinBasis hT).repr (shiftDelayCLM hL hT u.val) k) ^ 2) ≤ ‖u‖ ^ 2 := by
  let bS := halfIntSinBasis hT
  let bC := halfIntCosBasis hT
  have hfin_le : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, (Real.sqrt (halfIntFreq T k) *
        bS.repr (shiftDelayCLM hL hT u.val) k) ^ 2 ≤ ‖u‖ ^ 2 := by
    intro K
    have hN_le : ∀ N : ℕ, K ≤ N →
        ∑ k ∈ Finset.range K, (Real.sqrt (halfIntFreq T k) *
          bS.repr (shiftDelayCLM hL hT (halfInvSinCLM hT (finProj bS N u.halfVal))) k) ^ 2 ≤
          ‖u‖ ^ 2 := by
      intro N hKN
      let dN : Fin N → ℝ := fun i ↦ halfIntFreq T i.1
      let MN : Matrix (Fin N) (Fin N) ℝ := fun r c ↦
        bS.repr (shiftDelayCLM hL hT (halfIntSinLp hT c.1)) r.1
      let xN : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i : Fin N ↦ bS.repr u.halfVal i.1)
      have hMN₀ : ∀ z : EuclideanSpace ℝ (Fin N), ‖MN.toEuclideanLin z‖ ≤ 1 * ‖z‖ := by
        intro z
        rw [one_mul]
        have hMN_eq : ‖MN.toEuclideanLin z‖ =
            ‖finProj bS N (shiftDelayCLM hL hT (∑ c : Fin N, z.ofLp c • bS c.1))‖ := by
          have hmat_eq : MN =
              Matrix.of fun r c : Fin N ↦ bS.repr (shiftDelayCLM hL hT (bS c.1)) r.1 := by
            ext r c; simp [MN, bS, halfIntSinBasis_apply]
          rw [hmat_eq, finMatrix_norm_eq]
        rw [hMN_eq]
        calc ‖finProj bS N (shiftDelayCLM hL hT (∑ c : Fin N, z.ofLp c • bS c.1))‖
            ≤ ‖shiftDelayCLM hL hT (∑ c : Fin N, z.ofLp c • bS c.1)‖ := norm_finProj_le bS N _
          _ ≤ ‖∑ c : Fin N, z.ofLp c • bS c.1‖ := norm_shiftDelayCLM_apply_le hL hT _
          _ = ‖z‖ := norm_finSpan_eq bS z
      have hMN₁ : ∀ z : EuclideanSpace ℝ (Fin N),
          ‖(Matrix.diagonal dN * MN * Matrix.diagonal (fun i ↦ (dN i)⁻¹)).toEuclideanLin z‖ ≤
            1 * ‖z‖ := by
        intro z
        rw [one_mul]
        let MC : Matrix (Fin N) (Fin N) ℝ := fun r c ↦
          bC.repr (shiftDelayCLM hL hT (halfIntCosLp hT c.1)) r.1
        have hmat : Matrix.diagonal dN * MN * Matrix.diagonal (fun i ↦ (dN i)⁻¹) = MC := by
          ext r c
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_eq_single r]
          · simp [dN, MN, MC, bS, bC, halfIntCosBasis_repr_shiftDelayCLM_halfIntCosLp hL hT r.1 c.1]
            ring
          · intro j _ hjr; simp [Ne.symm hjr]
          · intro hnot; exact absurd (Finset.mem_univ r) hnot
        rw [hmat]
        have hMC_eq : ‖MC.toEuclideanLin z‖ =
            ‖finProj bC N (shiftDelayCLM hL hT (∑ c : Fin N, z.ofLp c • bC c.1))‖ := by
          have hmat_eq : MC =
              Matrix.of fun r c : Fin N ↦ bC.repr (shiftDelayCLM hL hT (bC c.1)) r.1 := by
            ext r c; simp [MC, bC, halfIntCosBasis_apply]
          rw [hmat_eq, finMatrix_norm_eq]
        rw [hMC_eq]
        calc ‖finProj bC N (shiftDelayCLM hL hT (∑ c : Fin N, z.ofLp c • bC c.1))‖
            ≤ ‖shiftDelayCLM hL hT (∑ c : Fin N, z.ofLp c • bC c.1)‖ := norm_finProj_le bC N _
          _ ≤ ‖∑ c : Fin N, z.ofLp c • bC c.1‖ := norm_shiftDelayCLM_apply_le hL hT _
          _ = ‖z‖ := norm_finSpan_eq bC z
      have hmat := matrix_half_interp_opNorm_sq_le dN (fun i ↦ halfIntFreq_pos hT i.1) MN
        zero_le_one zero_le_one hMN₀ hMN₁ xN
      have hX_eq : ‖(Matrix.diagonal (fun i ↦ Real.sqrt (dN i)) * MN *
          Matrix.diagonal (fun i ↦ (Real.sqrt (dN i))⁻¹)).toEuclideanLin xN‖ ^ 2 =
          ∑ k ∈ Finset.range N, (Real.sqrt (halfIntFreq T k) *
            bS.repr (shiftDelayCLM hL hT (halfInvSinCLM hT (finProj bS N u.halfVal))) k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hfin_range : (∑ i : Fin N, ‖((Matrix.diagonal (fun i ↦ Real.sqrt (dN i)) * MN *
            Matrix.diagonal (fun i ↦ (Real.sqrt (dN i))⁻¹)).toEuclideanLin xN).ofLp i‖ ^ 2) =
            ∑ k ∈ Finset.range N, (Real.sqrt (halfIntFreq T k) *
              bS.repr (shiftDelayCLM hL hT (halfInvSinCLM hT (finProj bS N u.halfVal))) k) ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hproj_eq : halfInvSinCLM hT (finProj bS N u.halfVal) =
              ∑ c : Fin N, ((Real.sqrt (dN c))⁻¹ * xN.ofLp c) • halfIntSinLp hT c.1 := by
            apply bS.repr.injective; ext m
            rw [halfIntSinBasis_repr_halfInvSinCLM, repr_finProj, map_sum]
            simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
              smul_eq_mul, ← halfIntSinBasis_apply]
            by_cases hm : m < N
            · simp only [hm, ↓reduceIte]
              rw [Finset.sum_eq_single ⟨m, hm⟩]
              · have h1 : bS.repr (bS m) m = 1 := by
                  rw [HilbertBasis.repr_self, lp.single_apply]; simp
                rw [h1]
                dsimp only [bS, dN, xN]
                rw [mul_one]
              · intro c _ hcm
                have hne : c.1 ≠ m := fun h ↦ hcm (Fin.ext h)
                rw [HilbertBasis.repr_self, lp.single_apply]
                simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · simp only [hm, ↓reduceIte, mul_zero]
              symm
              refine Finset.sum_eq_zero fun c _ ↦ ?_
              have hne : c.1 ≠ m := by omega
              rw [HilbertBasis.repr_self, lp.single_apply]
              simp [hne]
          have hcoord : ((Matrix.diagonal (fun i ↦ Real.sqrt (dN i)) * MN *
              Matrix.diagonal (fun i ↦ (Real.sqrt (dN i))⁻¹)).toEuclideanLin xN).ofLp r =
              Real.sqrt (halfIntFreq T r.1) *
                bS.repr (shiftDelayCLM hL hT (halfInvSinCLM hT (finProj bS N u.halfVal))) r.1 := by
            rw [hproj_eq, map_sum, map_sum]
            simp only [Matrix.toLpLin_apply 2 2, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
              lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
              smul_eq_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
              mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.sum_eq_single r]
            · simp only [↓reduceIte, dN, MN]; ring
            · intro j _ hjr
              have hne : r ≠ j := Ne.symm hjr
              simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ r) hnot
          rw [hcoord, Real.norm_eq_abs, sq_abs]
        exact hfin_range
      have hxN_le : ‖xN‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, HHalfLeftZero.norm_eq,
          (hasSum_sq_halfIntSinBasis_repr hT u.halfVal).tsum_eq.symm]
        have hsum := (hasSum_sq_halfIntSinBasis_repr hT u.halfVal).summable
        have hfin_eq : (∑ i : Fin N, ‖xN.ofLp i‖ ^ 2) =
            ∑ k ∈ Finset.range N, ((halfIntSinBasis hT).repr u.halfVal k) ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [bS, xN]
          simp [Real.norm_eq_abs, sq_abs]
        rw [hfin_eq]
        exact hsum.sum_le_tsum (Finset.range N) fun k _ ↦ sq_nonneg _
      have hsub_sum : ∑ k ∈ Finset.range K, (Real.sqrt (halfIntFreq T k) *
          bS.repr (shiftDelayCLM hL hT (halfInvSinCLM hT (finProj bS N u.halfVal))) k) ^ 2 ≤
          ∑ k ∈ Finset.range N, (Real.sqrt (halfIntFreq T k) *
            bS.repr (shiftDelayCLM hL hT (halfInvSinCLM hT (finProj bS N u.halfVal))) k) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKN) fun _ _ _ ↦ sq_nonneg _
      linarith
    have htend_N : Tendsto (fun N ↦ ∑ k ∈ Finset.range K, (Real.sqrt (halfIntFreq T k) *
        bS.repr (shiftDelayCLM hL hT (halfInvSinCLM hT (finProj bS N u.halfVal))) k) ^ 2)
        atTop (𝓝 (∑ k ∈ Finset.range K, (Real.sqrt (halfIntFreq T k) *
          bS.repr (shiftDelayCLM hL hT u.val) k) ^ 2)) := by
      suffices h_ind : ∀ s : Finset ℕ, Tendsto (fun N ↦ ∑ k ∈ s, (Real.sqrt (halfIntFreq T k) *
          bS.repr (shiftDelayCLM hL hT (halfInvSinCLM hT (finProj bS N u.halfVal))) k) ^ 2)
          atTop (𝓝 (∑ k ∈ s, (Real.sqrt (halfIntFreq T k) *
            bS.repr (shiftDelayCLM hL hT u.val) k) ^ 2)) from h_ind _
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact tendsto_const_nhds
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hc1 : Continuous (fun f : L2Interval T ↦ bS.repr f a) := by
          have hrew : (fun f : L2Interval T ↦ bS.repr f a) = fun f ↦ ⟪bS a, f⟫_ℝ := by
            ext f; exact HilbertBasis.repr_apply_apply bS f a
          rw [hrew]
          exact continuous_const.inner continuous_id
        have hc2 : Continuous (fun f : L2Interval T ↦ (Real.sqrt (halfIntFreq T a) *
            bS.repr (shiftDelayCLM hL hT (halfInvSinCLM hT f)) a) ^ 2) :=
          ((continuous_const.mul (hc1.comp
            ((shiftDelayCLM hL hT).continuous.comp (halfInvSinCLM hT).continuous))).pow 2)
        have ha_tend := (hc2.tendsto u.halfVal).comp (tendsto_finProj bS u.halfVal)
        have hadd := ha_tend.add ih
        dsimp only [Function.comp_def] at hadd
        simpa only [u.val_eq] using hadd
    exact le_of_tendsto htend_N
      (eventually_atTop.mpr ⟨K, fun N hKN ↦ hN_le N hKN⟩)
  exact ⟨summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin_le,
    Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin_le⟩

/-- Restriction of `S_L` to `H^{1/2}_{0,}(0, T)` as a contraction `S_L : H^{1/2}_{0,}(0, T) \to_L
H^{1/2}_{0,}(0, T)`, proved via finite-dimensional `\theta = 1/2` spectral interpolation. -/
def shiftDelayHHalfLeftCLM {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    HHalfLeftZero hT →L[ℝ] HHalfLeftZero hT :=
  let mkCoeff : HHalfLeftZero hT → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦
    ⟨fun k ↦ Real.sqrt (halfIntFreq T k) *
      (halfIntSinBasis hT).repr (shiftDelayCLM hL hT u.val) k, by
      change Memℓp _ 2
      rw [memℓp_gen_iff (by norm_num)]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (shiftDelayHHalf_coeff_bound hL hT u).1⟩
  let mkHalf : HHalfLeftZero hT → HHalfLeftZero hT := fun u ↦
    let hv : L2Interval T := (halfIntSinBasis hT).repr.symm (mkCoeff u)
    ⟨shiftDelayCLM hL hT u.val, hv, by
      apply (halfIntSinBasis hT).repr.injective; ext k
      rw [halfIntSinBasis_repr_halfInvSinCLM]
      have hhv : (halfIntSinBasis hT).repr hv k =
          Real.sqrt (halfIntFreq T k) *
            (halfIntSinBasis hT).repr (shiftDelayCLM hL hT u.val) k := by
        have hrep : (halfIntSinBasis hT).repr hv = mkCoeff u :=
          (halfIntSinBasis hT).repr.apply_symm_apply (mkCoeff u)
        rw [hrep]
      rw [hhv, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (halfIntFreq_pos hT k)).ne',
        one_mul]⟩
  have hmkHalf_repr : ∀ (u : HHalfLeftZero hT) (k : ℕ),
      (halfIntSinBasis hT).repr (mkHalf u).halfVal k =
        Real.sqrt (halfIntFreq T k) * (halfIntSinBasis hT).repr (shiftDelayCLM hL hT u.val) k := by
    intro u k
    have hrep : (halfIntSinBasis hT).repr (mkHalf u).halfVal = mkCoeff u :=
      (halfIntSinBasis hT).repr.apply_symm_apply (mkCoeff u)
    rw [hrep]
  LinearMap.mkContinuous
    { toFun := mkHalf
      map_add' := fun u v ↦ by
        refine HHalfLeftZero.ext ?_ ?_
        · change shiftDelayCLM hL hT (u.val + v.val) =
            shiftDelayCLM hL hT u.val + shiftDelayCLM hL hT v.val
          exact map_add _ _ _
        · apply (halfIntSinBasis hT).repr.injective; ext k
          have h2 : (halfIntSinBasis hT).repr (mkHalf u + mkHalf v).halfVal k =
              (halfIntSinBasis hT).repr (mkHalf u).halfVal k +
                (halfIntSinBasis hT).repr (mkHalf v).halfVal k := by
            change (halfIntSinBasis hT).repr ((mkHalf u).halfVal + (mkHalf v).halfVal) k = _
            rw [map_add, lp.coeFn_add, Pi.add_apply]
          rw [hmkHalf_repr, h2, hmkHalf_repr, hmkHalf_repr]
          change Real.sqrt (halfIntFreq T k) *
              (halfIntSinBasis hT).repr (shiftDelayCLM hL hT (u.val + v.val)) k =
            Real.sqrt (halfIntFreq T k) *
              (halfIntSinBasis hT).repr (shiftDelayCLM hL hT u.val) k +
            Real.sqrt (halfIntFreq T k) *
              (halfIntSinBasis hT).repr (shiftDelayCLM hL hT v.val) k
          rw [map_add, map_add, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun r u ↦ by
        refine HHalfLeftZero.ext ?_ ?_
        · change shiftDelayCLM hL hT (r • u.val) = r • shiftDelayCLM hL hT u.val
          exact map_smul _ _ _
        · apply (halfIntSinBasis hT).repr.injective; ext k
          have h2 : (halfIntSinBasis hT).repr ((RingHom.id ℝ r) • mkHalf u).halfVal k =
              r * (halfIntSinBasis hT).repr (mkHalf u).halfVal k := by
            rw [RingHom.id_apply]
            change (halfIntSinBasis hT).repr (r • (mkHalf u).halfVal) k = _
            rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          rw [hmkHalf_repr, h2, hmkHalf_repr]
          change Real.sqrt (halfIntFreq T k) *
              (halfIntSinBasis hT).repr (shiftDelayCLM hL hT (r • u.val)) k =
            r * (Real.sqrt (halfIntFreq T k) *
              (halfIntSinBasis hT).repr (shiftDelayCLM hL hT u.val) k)
          rw [map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    1
    (fun u ↦ by
      rw [one_mul]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      change ‖(mkHalf u).halfVal‖ ^ 2 ≤ ‖u‖ ^ 2
      rw [HHalfLeftZero.norm_eq,
        (hasSum_sq_halfIntSinBasis_repr hT (mkHalf u).halfVal).tsum_eq.symm]
      have hrew : (fun k : ℕ ↦ ((halfIntSinBasis hT).repr (mkHalf u).halfVal k) ^ 2) =
          fun k : ℕ ↦ (Real.sqrt (halfIntFreq T k) *
            (halfIntSinBasis hT).repr (shiftDelayCLM hL hT u.val) k) ^ 2 := by
        ext k; rw [hmkHalf_repr]
      rw [hrew]
      exact (shiftDelayHHalf_coeff_bound hL hT u).2)

@[simp]
theorem shiftDelayHHalfLeftCLM_val {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (u : HHalfLeftZero hT) :
    (shiftDelayHHalfLeftCLM hL hT u).val = shiftDelayCLM hL hT u.val := by
  dsimp only [shiftDelayHHalfLeftCLM]
  rw [LinearMap.mkContinuous_apply]; rfl

theorem norm_shiftDelayHHalfLeftCLM_le_one {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ‖shiftDelayHHalfLeftCLM hL hT‖ ≤ 1 := by
  dsimp only [shiftDelayHHalfLeftCLM]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Restriction of `\partial_t V` to `H^{1/2}_{0,}(\Sigma)` as a continuous linear operator. -/
def dtSingleLayerHHalfOp {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    HHalfLeftZeroSigma hT →L[ℝ] HHalfLeftZeroSigma hT :=
  let π₁ : HHalfLeftZeroSigma hT →L[ℝ] HHalfLeftZero hT :=
    WithLp.fstL 2 ℝ (HHalfLeftZero hT) (HHalfLeftZero hT)
  let π₂ : HHalfLeftZeroSigma hT →L[ℝ] HHalfLeftZero hT :=
    WithLp.sndL 2 ℝ (HHalfLeftZero hT) (HHalfLeftZero hT)
  let S := shiftDelayHHalfLeftCLM hL hT
  (WithLp.prodContinuousLinearEquiv 2 ℝ (HHalfLeftZero hT)
    (HHalfLeftZero hT)).symm.toContinuousLinearMap ∘L
    (((1 / 2 : ℝ) • (π₁ + S.comp π₂)).prod ((1 / 2 : ℝ) • (S.comp π₁ + π₂)))

@[simp]
theorem dtSingleLayerHHalfOp_fst {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u : HHalfLeftZeroSigma hT) :
    WithLp.fst (dtSingleLayerHHalfOp hL hT u) =
      (1 / 2 : ℝ) • (WithLp.fst u + shiftDelayHHalfLeftCLM hL hT (WithLp.snd u)) := by
  dsimp only [dtSingleLayerHHalfOp]; simp

@[simp]
theorem dtSingleLayerHHalfOp_snd {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u : HHalfLeftZeroSigma hT) :
    WithLp.snd (dtSingleLayerHHalfOp hL hT u) =
      (1 / 2 : ℝ) • (shiftDelayHHalfLeftCLM hL hT (WithLp.fst u) + WithLp.snd u) := by
  dsimp only [dtSingleLayerHHalfOp]; simp

/-- Off-diagonal causal shift operator `J_{1/2}(u_0, u_L) = (S_L u_L, S_L u_0)` on
`H^{1/2}_{0,}(\Sigma)`, nilpotent of order `\lceil T / L \rceil`. -/
def offDiagShiftHHalfOp {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    HHalfLeftZeroSigma hT →L[ℝ] HHalfLeftZeroSigma hT :=
  let π₁ : HHalfLeftZeroSigma hT →L[ℝ] HHalfLeftZero hT :=
    WithLp.fstL 2 ℝ (HHalfLeftZero hT) (HHalfLeftZero hT)
  let π₂ : HHalfLeftZeroSigma hT →L[ℝ] HHalfLeftZero hT :=
    WithLp.sndL 2 ℝ (HHalfLeftZero hT) (HHalfLeftZero hT)
  let S := shiftDelayHHalfLeftCLM hL hT
  (WithLp.prodContinuousLinearEquiv 2 ℝ (HHalfLeftZero hT)
    (HHalfLeftZero hT)).symm.toContinuousLinearMap ∘L ((S.comp π₂).prod (S.comp π₁))

@[simp]
theorem offDiagShiftHHalfOp_fst {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u : HHalfLeftZeroSigma hT) :
    WithLp.fst (offDiagShiftHHalfOp hL hT u) =
      shiftDelayHHalfLeftCLM hL hT (WithLp.snd u) := by
  dsimp only [offDiagShiftHHalfOp]; simp

@[simp]
theorem offDiagShiftHHalfOp_snd {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u : HHalfLeftZeroSigma hT) :
    WithLp.snd (offDiagShiftHHalfOp hL hT u) =
      shiftDelayHHalfLeftCLM hL hT (WithLp.fst u) := by
  dsimp only [offDiagShiftHHalfOp]; simp

private lemma offDiagShiftHHalfOp_pow_val {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (m : ℕ)
    (u : HHalfLeftZeroSigma hT) :
    (WithLp.fst ((offDiagShiftHHalfOp hL hT ^ m) u)).val =
      ((shiftDelayCLM hL hT) ^ m)
        (if m % 2 = 0 then (WithLp.fst u).val else (WithLp.snd u).val) ∧
    (WithLp.snd ((offDiagShiftHHalfOp hL hT ^ m) u)).val =
      ((shiftDelayCLM hL hT) ^ m)
        (if m % 2 = 0 then (WithLp.snd u).val else (WithLp.fst u).val) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have h1 : (WithLp.fst (offDiagShiftHHalfOp hL hT ((offDiagShiftHHalfOp hL hT ^ k) u))).val =
        shiftDelayCLM hL hT (WithLp.snd ((offDiagShiftHHalfOp hL hT ^ k) u)).val := by
      rw [offDiagShiftHHalfOp_fst, shiftDelayHHalfLeftCLM_val]
    have h2 : (WithLp.snd (offDiagShiftHHalfOp hL hT ((offDiagShiftHHalfOp hL hT ^ k) u))).val =
        shiftDelayCLM hL hT (WithLp.fst ((offDiagShiftHHalfOp hL hT ^ k) u)).val := by
      rw [offDiagShiftHHalfOp_snd, shiftDelayHHalfLeftCLM_val]
    rw [h1, h2, ih.2, ih.1]
    by_cases hk : k % 2 = 0
    · have hk1 : ¬ ((k + 1) % 2 = 0) := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1]

/-- Nilpotency of `offDiagShiftHHalfOp` on `H^{1/2}_{0,}(\Sigma)`:
`J_{1/2}^{\lceil T/L \rceil} = 0`. -/
theorem offDiagShiftHHalfOp_pow_ceil_eq_zero {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    (offDiagShiftHHalfOp hL hT) ^ (numTimeSlices T L) = 0 := by
  ext1 u
  apply WithLp.ofLp_injective (p := 2)
  have hpow := offDiagShiftHHalfOp_pow_val hL hT (numTimeSlices T L) u
  have hnil := shiftDelayCLM_pow_ceil_eq_zero hL hT
  refine Prod.ext (HHalfLeftZero.ext ?_ ?_) (HHalfLeftZero.ext ?_ ?_)
  · change (WithLp.fst ((offDiagShiftHHalfOp hL hT ^ numTimeSlices T L) u)).val = _
    rw [hpow.1, numTimeSlices_def, hnil]; rfl
  · apply (halfInvSinCLM_injective hT)
    change halfInvSinCLM hT
        (WithLp.fst ((offDiagShiftHHalfOp hL hT ^ numTimeSlices T L) u)).halfVal =
      halfInvSinCLM hT (WithLp.fst (0 : HHalfLeftZeroSigma hT)).halfVal
    rw [← (WithLp.fst ((offDiagShiftHHalfOp hL hT ^ numTimeSlices T L) u)).val_eq, hpow.1,
      numTimeSlices_def, hnil]
    change 0 = halfInvSinCLM hT 0
    rw [map_zero]
  · change (WithLp.snd ((offDiagShiftHHalfOp hL hT ^ numTimeSlices T L) u)).val = _
    rw [hpow.2, numTimeSlices_def, hnil]; rfl
  · apply (halfInvSinCLM_injective hT)
    change halfInvSinCLM hT
        (WithLp.snd ((offDiagShiftHHalfOp hL hT ^ numTimeSlices T L) u)).halfVal =
      halfInvSinCLM hT (WithLp.snd (0 : HHalfLeftZeroSigma hT)).halfVal
    rw [← (WithLp.snd ((offDiagShiftHHalfOp hL hT ^ numTimeSlices T L) u)).val_eq, hpow.2,
      numTimeSlices_def, hnil]
    change 0 = halfInvSinCLM hT 0
    rw [map_zero]

private lemma neumann_left_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) (n : ℕ) :
    (∑ m ∈ Finset.range n, ((-1 : ℝ) ^ m) • (J ^ m)) * (1 + J) =
      1 - ((-1 : ℝ) ^ n) • (J ^ n) := by
  rw [Finset.sum_mul]
  simp_rw [mul_add, mul_one, ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
    ← ContinuousLinearMap.mul_def, ← pow_succ]
  have hshift : ∑ m ∈ Finset.range n, (-1 : ℝ) ^ m • J ^ (m + 1) =
      -(∑ m ∈ Finset.range n, (-1 : ℝ) ^ (m + 1) • J ^ (m + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hneg : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m + 1)) := by rw [pow_succ]; ring
    rw [hneg, neg_smul]
  rw [Finset.sum_add_distrib, hshift, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun m : ℕ ↦ (-1 : ℝ) ^ m • J ^ m) n]
  simp

private lemma neumann_right_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) (n : ℕ) :
    (1 + J) * (∑ m ∈ Finset.range n, ((-1 : ℝ) ^ m) • (J ^ m)) =
      1 - ((-1 : ℝ) ^ n) • (J ^ n) := by
  rw [Finset.mul_sum]
  simp_rw [add_mul, one_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_smul,
    ← ContinuousLinearMap.mul_def, ← pow_succ']
  have hshift : ∑ m ∈ Finset.range n, (-1 : ℝ) ^ m • J ^ (m + 1) =
      -(∑ m ∈ Finset.range n, (-1 : ℝ) ^ (m + 1) • J ^ (m + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hneg : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m + 1)) := by rw [pow_succ]; ring
    rw [hneg, neg_smul]
  rw [Finset.sum_add_distrib, hshift, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun m : ℕ ↦ (-1 : ℝ) ^ m • J ^ m) n]
  simp

/-- Topological linear isomorphism `\partial_t V : H^{1/2}_{0,}(\Sigma) \simeq_L
H^{1/2}_{0,}(\Sigma)`, inverted explicitly via the finite Neumann series of
`offDiagShiftHHalfOp`. -/
def dtSingleLayerHHalfCLE {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    HHalfLeftZeroSigma hT ≃L[ℝ] HHalfLeftZeroSigma hT :=
  let J := offDiagShiftHHalfOp hL hT
  let n := numTimeSlices T L
  let invOp : HHalfLeftZeroSigma hT →L[ℝ] HHalfLeftZeroSigma hT :=
    (2 : ℝ) • ∑ m ∈ Finset.range n, ((-1 : ℝ) ^ m) • (J ^ m)
  have hdt_eq : dtSingleLayerHHalfOp hL hT = (1 / 2 : ℝ) • (1 + J) := by
    ext1 u; apply WithLp.ofLp_injective (p := 2)
    ext1
    · change WithLp.fst (dtSingleLayerHHalfOp hL hT u) = _
      rw [dtSingleLayerHHalfOp_fst]
      change (1 / 2 : ℝ) • (WithLp.fst u + shiftDelayHHalfLeftCLM hL hT (WithLp.snd u)) =
        (1 / 2 : ℝ) • (WithLp.fst u + WithLp.fst (J u))
      rw [offDiagShiftHHalfOp_fst]
    · change WithLp.snd (dtSingleLayerHHalfOp hL hT u) = _
      rw [dtSingleLayerHHalfOp_snd]
      change (1 / 2 : ℝ) • (shiftDelayHHalfLeftCLM hL hT (WithLp.fst u) + WithLp.snd u) =
        (1 / 2 : ℝ) • (WithLp.snd u + WithLp.snd (J u))
      rw [offDiagShiftHHalfOp_snd, add_comm]
  have hnil : J ^ n = 0 := offDiagShiftHHalfOp_pow_ceil_eq_zero hL hT
  have hleft_op : invOp * dtSingleLayerHHalfOp hL hT = 1 := by
    dsimp only [invOp]
    rw [hdt_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, ← ContinuousLinearMap.mul_def,
      neumann_left_id, hnil, smul_zero, sub_zero]
  have hright_op : dtSingleLayerHHalfOp hL hT * invOp = 1 := by
    dsimp only [invOp]
    rw [hdt_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul,
      show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, one_smul, ← ContinuousLinearMap.mul_def,
      neumann_right_id, hnil, smul_zero, sub_zero]
  { toLinearEquiv :=
      { toFun := dtSingleLayerHHalfOp hL hT
        invFun := invOp
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun u ↦ by
          have h := DFunLike.congr_fun hleft_op u
          exact h
        right_inv := fun u ↦ by
          have h := DFunLike.congr_fun hright_op u
          exact h }
    continuous_toFun := (dtSingleLayerHHalfOp hL hT).continuous
    continuous_invFun := invOp.continuous }

@[simp]
theorem dtSingleLayerHHalfCLE_apply {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u : HHalfLeftZeroSigma hT) :
    dtSingleLayerHHalfCLE hL hT u = dtSingleLayerHHalfOp hL hT u := by
  dsimp only [dtSingleLayerHHalfCLE]; rfl

/-- **Section 2 interpolation isomorphism (Eq. 2.11, line 551)**:
`V : [H^{1/2}_{,0}(\Sigma)]' \simeq_L H^{1/2}_{0,}(\Sigma)` is a topological linear isomorphism,
defined by `V = (\partial_t V) \circ \partial_t^{-1}`. -/
def singleLayerEnergyCLE {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    StrongDual ℝ (HHalfRightZeroSigma hT) ≃L[ℝ] HHalfLeftZeroSigma hT :=
  (volterraHHalf hT).toContinuousLinearEquiv.trans (dtSingleLayerHHalfCLE hL hT)

/-- On `L^2(\Sigma)`, the `.val` coordinates of `singleLayerEnergyCLE` agree with
`singleLayerL2Op`. -/
@[simp]
theorem singleLayerEnergyCLE_l2_fst_val {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    (WithLp.fst (singleLayerEnergyCLE hL hT (l2ToHHalfRightZeroSigmaDual hT w))).val =
      WithLp.fst (singleLayerL2Op hL hT w) := by
  have hw := DFunLike.congr_fun (dtSingleLayerOp_comp_volterraSigma hL hT) w
  have h1 := congr_arg WithLp.fst hw
  simp only [ContinuousLinearMap.comp_apply, dtSingleLayerOp_fst] at h1
  rw [singleLayerEnergyCLE, ContinuousLinearEquiv.trans_apply, dtSingleLayerHHalfCLE_apply,
    dtSingleLayerHHalfOp_fst]
  change (1 / 2 : ℝ) • ((WithLp.fst (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w))).val +
    (shiftDelayHHalfLeftCLM hL hT
      (WithLp.snd (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w)))).val) =
    WithLp.fst (singleLayerL2Op hL hT w)
  have hf1 : (WithLp.fst (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w))).val =
      WithLp.fst (volterraSigma hT w) := volterraHHalf_l2_fst_val hT w
  have hf2 : (WithLp.snd (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w))).val =
      WithLp.snd (volterraSigma hT w) := volterraHHalf_l2_snd_val hT w
  rw [shiftDelayHHalfLeftCLM_val, hf1, hf2]
  exact h1

@[simp]
theorem singleLayerEnergyCLE_l2_snd_val {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    (WithLp.snd (singleLayerEnergyCLE hL hT (l2ToHHalfRightZeroSigmaDual hT w))).val =
      WithLp.snd (singleLayerL2Op hL hT w) := by
  have hw := DFunLike.congr_fun (dtSingleLayerOp_comp_volterraSigma hL hT) w
  have h2 := congr_arg WithLp.snd hw
  simp only [ContinuousLinearMap.comp_apply, dtSingleLayerOp_snd] at h2
  rw [singleLayerEnergyCLE, ContinuousLinearEquiv.trans_apply, dtSingleLayerHHalfCLE_apply,
    dtSingleLayerHHalfOp_snd]
  change (1 / 2 : ℝ) • ((shiftDelayHHalfLeftCLM hL hT
    (WithLp.fst (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w)))).val +
    (WithLp.snd (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w))).val) =
    WithLp.snd (singleLayerL2Op hL hT w)
  have hf1 : (WithLp.fst (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w))).val =
      WithLp.fst (volterraSigma hT w) := volterraHHalf_l2_fst_val hT w
  have hf2 : (WithLp.snd (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w))).val =
      WithLp.snd (volterraSigma hT w) := volterraHHalf_l2_snd_val hT w
  rw [shiftDelayHHalfLeftCLM_val, hf1, hf2]
  exact h2

/-- **Inf-sup stability of the single-layer operator (``, Eq. 2.12,
lines 562–567)**: there exists a constant `c_S > 0` such that
`c_S ‖w‖_{[H^{1/2}_{,0}(\Sigma)]'} \le \sup_{0 \neq v \in [H^{1/2}_{0,}(\Sigma)]'}
\frac{|\langle V w, v \rangle_\Sigma|}{‖v‖_{[H^{1/2}_{0,}(\Sigma)]'}}`
for all `w \in [H^{1/2}_{,0}(\Sigma)]'`. -/
theorem inf_sup_singleLayerEnergy {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ∃ cS > 0, ∀ w : StrongDual ℝ (HHalfRightZeroSigma hT),
      cS * ‖w‖ ≤ ⨆ (v : StrongDual ℝ (HHalfLeftZeroSigma hT)) (_ : v ≠ 0),
        |v (singleLayerEnergyCLE hL hT w)| / ‖v‖ := by
  let Vinv := (singleLayerEnergyCLE hL hT).symm.toContinuousLinearMap
  let cS : ℝ := (‖Vinv‖ + 1)⁻¹
  refine ⟨cS, by positivity, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · subst hw
    simp only [norm_zero, mul_zero, map_zero, abs_zero, zero_div]
    exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ le_rfl
  · have hVw_ne : singleLayerEnergyCLE hL hT w ≠ 0 :=
      (singleLayerEnergyCLE hL hT).map_ne_zero_iff.mpr hw
    have hw_le : ‖w‖ ≤ (‖Vinv‖ + 1) * ‖singleLayerEnergyCLE hL hT w‖ := by
      have h1 : w = Vinv (singleLayerEnergyCLE hL hT w) :=
        ((singleLayerEnergyCLE hL hT).symm_apply_apply w).symm
      calc ‖w‖ = ‖Vinv (singleLayerEnergyCLE hL hT w)‖ := congr_arg norm h1
        _ ≤ ‖Vinv‖ * ‖singleLayerEnergyCLE hL hT w‖ := Vinv.le_opNorm _
        _ ≤ (‖Vinv‖ + 1) * ‖singleLayerEnergyCLE hL hT w‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hcS_le : cS * ‖w‖ ≤ ‖singleLayerEnergyCLE hL hT w‖ := by
      rw [inv_mul_le_iff₀ (by positivity)]
      exact hw_le
    let v₀ : StrongDual ℝ (HHalfLeftZeroSigma hT) :=
      InnerProductSpace.toDual ℝ (HHalfLeftZeroSigma hT) (singleLayerEnergyCLE hL hT w)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      apply hVw_ne
      exact (InnerProductSpace.toDual ℝ (HHalfLeftZeroSigma hT)).injective
        (by simpa [v₀] using h0)
    have hv₀_norm : ‖v₀‖ = ‖singleLayerEnergyCLE hL hT w‖ :=
      (InnerProductSpace.toDual ℝ (HHalfLeftZeroSigma hT)).norm_map _
    have hv₀_eval : |v₀ (singleLayerEnergyCLE hL hT w)| / ‖v₀‖ =
        ‖singleLayerEnergyCLE hL hT w‖ := by
      rw [hv₀_norm]
      change |⟪singleLayerEnergyCLE hL hT w, singleLayerEnergyCLE hL hT w⟫_ℝ| /
        ‖singleLayerEnergyCLE hL hT w‖ = ‖singleLayerEnergyCLE hL hT w‖
      rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hVw_ne)]
    refine hcS_le.trans (hv₀_eval.symm.trans_le ?_)
    have hbdd : BddAbove (Set.range fun v : StrongDual ℝ (HHalfLeftZeroSigma hT) ↦
        ⨆ (_ : v ≠ 0), |v (singleLayerEnergyCLE hL hT w)| / ‖v‖) := by
      refine ⟨‖singleLayerEnergyCLE hL hT w‖, ?_⟩
      rintro _ ⟨v, rfl⟩
      by_cases hv : v = 0
      · subst hv; simp [norm_nonneg]
      · simp only [hv, ne_eq, not_false_eq_true, ciSup_pos]
        exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mpr
          (by simpa [mul_comm] using v.le_opNorm (singleLayerEnergyCLE hL hT w))
    exact (by simp [hv₀_ne] : |v₀ (singleLayerEnergyCLE hL hT w)| / ‖v₀‖ ≤
      ⨆ (_ : v₀ ≠ 0), |v₀ (singleLayerEnergyCLE hL hT w)| / ‖v₀‖).trans
      (le_ciSup hbdd v₀)

end SingleLayerEnergy

end Papers.arxiv_2106_01646
