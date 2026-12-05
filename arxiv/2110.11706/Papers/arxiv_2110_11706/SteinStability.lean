module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, "The convergence analysis
   of an accelerated iteration for solving algebraic Riccati equations", arXiv:2110.11706v1,
   https://arxiv.org/abs/2110.11706v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11706.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Stein Matrix Operator Inertia, Jordan Block Rigidity, and Stability of PD DARE Solutions

Formalizes the discrete-time Stein matrix operator theory and stability criteria for positive
definite solutions of the complex discrete-time algebraic Riccati equation (DARE):

1. **Infinite series inverse `steinSeries`**: For `isDiscreteAsympStable A`, the series
   `steinSeries A Q = ∑' k : ℕ, (Aᴴ) ^ k * Q * A ^ k` converges absolutely, preserves PSD, PD,
   and the Loewner order, and satisfies `steinOp A (steinSeries A Q) = Q` and
   `steinSeries A (steinOp A X) = X`.
2. **Discrete-time Stein stability characterization (`\label{op}`)**: Existence of `X₀ > 0`
   with `steinOp A X₀ > 0` (resp. `steinOp A X₀ ≥ 0`) is equivalent to `isDiscreteAsympStable A`
   (resp. `isDiscreteLyapStable A`), with universal unimodular nullity lower bound and attainment.
3. **Signed Stein equations (`\label{DLMEP}`)**: Asymptotic and Lyapunov stability criteria for
   `X - Aᴴ * X * A = Q` and `X + Aᴴ * X * A = Q`.
4. **Jordan canonical block rigidity (`\label{op1}`)**: Classification of PSD matrices `X_p`
   with `steinOp J X_p ≥ 0` on upper Jordan blocks and Jordan normal matrices with `1 ≤ ‖μ i‖`.
5. **Stability of PD DARE solutions**: Under `G ≥ 0` and `H ≥ 0`, every positive definite solution
   `X` of `dareOp A G H X = X` has Lyapunov-stable closed-loop matrix `closedLoop A G X` (hence is
   almost stabilizing), and is stabilizing when `H > 0`.

## Main declarations

* `Papers.arxiv_2110_11706.steinSeries`, `Papers.arxiv_2110_11706.summable_steinSeries`,
  `Papers.arxiv_2110_11706.posSemidef_steinSeries`,
  `Papers.arxiv_2110_11706.posDef_steinSeries`, `Papers.arxiv_2110_11706.steinSeries_mono`,
  `Papers.arxiv_2110_11706.steinOp_steinSeries`, `Papers.arxiv_2110_11706.steinSeries_steinOp`.
* `Papers.arxiv_2110_11706.steinOp_posDef_iff_isDiscreteAsympStable`,
  `Papers.arxiv_2110_11706.steinOp_posSemidef_iff_isDiscreteLyapStable`,
  `Papers.arxiv_2110_11706.card_unimodular_charpoly_roots_le_nullity_steinOp`,
  `Papers.arxiv_2110_11706.exists_posDef_steinOp_posSemidef_nullity_eq`.
* `Papers.arxiv_2110_11706.isDiscreteAsympStable_of_steinSub_posDef`,
  `Papers.arxiv_2110_11706.isDiscreteLyapStable_of_steinSub_posSemidef`,
  `Papers.arxiv_2110_11706.isDiscreteAsympStable_of_steinAdd_posDef`,
  `Papers.arxiv_2110_11706.isDiscreteLyapStable_of_steinAdd_posSemidef`.
* `Papers.arxiv_2110_11706.steinOp_upperJordanBlock_posSemidef_classify`,
  `Papers.arxiv_2110_11706.steinOp_jordanNormalMatrix_eq_zero_of_posSemidef`,
  `Papers.arxiv_2110_11706.jordanNormalMatrix_block_eq_zero_of_norm_gt_one`,
  `Papers.arxiv_2110_11706.eq_zero_of_steinOp_jordanNormalMatrix_posSemidef_of_one_lt`.
* `Papers.arxiv_2110_11706.posDef_dareSol_isDiscreteLyapStable`,
  `Papers.arxiv_2110_11706.posDef_dareSol_isAlmostStabilizing`,
  `Papers.arxiv_2110_11706.posDef_dareSol_isDiscreteAsympStable_of_posDef`.

## Source correspondence

Corresponds to `CDARE_by_Chiang_1009_revise.tex`
(`arXiv:2110.11706v1`, 2021-10-22):
* Section 2 (lines 472–474) and Appendix (lines 1360–1362): `steinSeries` and `S_A⁻¹`.
* Section 2, Lemma `\label{op}` (lines 493–500) and Appendix (lines 1358–1382).
* Section 2, Corollary `\label{DLMEP}` (lines 502–522).
* Section 2, Lemma `\label{op1}` (lines 524–559).
* Section 3.1, Theorem (lines 674–681).

## Formalization notes

* In Lemma `\label{op}` (2) (`arXiv:2110.11706v1`, lines 497–498 and Appendix lines 1370–1380), an
  arbitrary `X₀ > 0` with `S_A(X₀) ≥ 0` can have nullity strictly exceeding the number of
  unimodular eigenvalues (e.g. `A = [[0, 1], [0, 0]]`, `X₀ = I₂`); the Appendix constructs a
  specific `X₀ > 0` attaining equality. Both `card_unimodular_charpoly_roots_le_nullity_steinOp`
  and `exists_posDef_steinOp_posSemidef_nullity_eq` are proved.
-/

public section

open Filter Matrix
open scoped Topology MatrixOrder ComplexOrder

namespace Papers.arxiv_2110_11706

/-! ### 1. Infinite Series Inverse `steinSeries` of the Stein Operator -/

section SteinSeries

variable {n : ℕ}

/-- The infinite Stein series `S_A⁻¹(Q) = ∑' k : ℕ, (Aᴴ) ^ k * Q * A ^ k`. -/
noncomputable def steinSeries (A Q : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑' k : ℕ, (Aᴴ) ^ k * Q * A ^ k

/-- Definitional formula for `steinSeries`. -/
theorem steinSeries_def (A Q : Matrix (Fin n) (Fin n) ℂ) :
    steinSeries A Q = ∑' k : ℕ, (Aᴴ) ^ k * Q * A ^ k := by rfl

open scoped Matrix.Norms.L2Operator ENNReal in
private lemma exists_geom_bound_of_isDiscreteAsympStable {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : isDiscreteAsympStable A) :
    ∃ (C r : ℝ), 0 < C ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ),
        ‖(Aᴴ) ^ k * M * A ^ k‖ ≤ (C ^ 2 * ‖M‖) * (r ^ 2) ^ k := by
  rw [isDiscreteAsympStable_iff, spectrum.spectralRadius_eq_gelfandRadius] at hA
  have hlt : gelfandRadius A < 1 := by
    rw [← ENNReal.ofReal_one] at hA
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hA
  have hnonneg : 0 ≤ gelfandRadius A := gelfandRadius_nonneg A
  let r : ℝ := (gelfandRadius A + 1) / 2
  obtain ⟨C, hC, hbound⟩ :=
    norm_pow_le_mul_pow_of_gelfandRadius_lt A (r := r) (by dsimp [r]; linarith)
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  refine ⟨C, r, hC, hr0, by dsimp [r]; linarith, fun M k ↦ ?_⟩
  have hconj : ‖(Aᴴ) ^ k‖ = ‖A ^ k‖ := by rw [← star_eq_conjTranspose, ← star_pow, norm_star]
  have h1 : ‖(Aᴴ) ^ k * M * A ^ k‖ ≤ ‖(Aᴴ) ^ k‖ * ‖M‖ * ‖A ^ k‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  rw [hconj] at h1
  have hk := hbound k
  have h2 : ‖A ^ k‖ * ‖M‖ * ‖A ^ k‖ ≤ (C * r ^ k) * ‖M‖ * (C * r ^ k) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hk (norm_nonneg M)) hk (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC.le (pow_nonneg hr0 k)) (norm_nonneg M))
  exact h1.trans (h2.trans_eq (by rw [pow_right_comm r 2 k]; ring))

open scoped Matrix.Norms.L2Operator in
private lemma summable_norm_steinSeries {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : isDiscreteAsympStable A) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Summable fun k : ℕ ↦ ‖(Aᴴ) ^ k * Q * A ^ k‖ := by
  obtain ⟨C, r, _, hr0, hr1, hbound⟩ := exists_geom_bound_of_isDiscreteAsympStable hA
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound Q)
    ((summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left (C ^ 2 * ‖Q‖))

open scoped Matrix.Norms.L2Operator in
private lemma summable_steinSeries_aux {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : isDiscreteAsympStable A) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Summable fun k : ℕ ↦ (Aᴴ) ^ k * Q * A ^ k :=
  (summable_norm_steinSeries hA Q).of_norm

/-- When `A` is discrete-time asymptotically stable, `fun k ↦ (Aᴴ) ^ k * Q * A ^ k` is summable. -/
theorem summable_steinSeries {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : isDiscreteAsympStable A) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Summable fun k : ℕ ↦ (Aᴴ) ^ k * Q * A ^ k :=
  summable_steinSeries_aux hA Q

private lemma term_posSemidef {A Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef) (k : ℕ) :
    ((Aᴴ) ^ k * Q * A ^ k).PosSemidef := by
  have hpow : (Aᴴ) ^ k = (A ^ k)ᴴ := by
    rw [← star_eq_conjTranspose, ← star_pow, star_eq_conjTranspose]
  rw [hpow]
  exact hQ.conjTranspose_mul_mul_same (A ^ k)

/-- `steinSeries A Q` is positive semidefinite when `A` is asymptotically stable and `Q ≥ 0`. -/
theorem posSemidef_steinSeries {A Q : Matrix (Fin n) (Fin n) ℂ}
    (hA : isDiscreteAsympStable A) (hQ : Q.PosSemidef) :
    (steinSeries A Q).PosSemidef := by
  rw [steinSeries_def]
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto (summable_steinSeries hA Q).hasSum
    (Eventually.of_forall fun s ↦ ?_)
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero
    fun k _ ↦ term_posSemidef hQ k

/-- `steinSeries A Q` is positive definite when `A` is asymptotically stable and `Q > 0`. -/
theorem posDef_steinSeries {A Q : Matrix (Fin n) (Fin n) ℂ}
    (hA : isDiscreteAsympStable A) (hQ : Q.PosDef) :
    (steinSeries A Q).PosDef := by
  have hf := summable_steinSeries hA Q
  rw [steinSeries_def, hf.tsum_eq_zero_add]
  simp only [pow_zero, Matrix.one_mul, Matrix.mul_one]
  have htail : (∑' k : ℕ, (Aᴴ) ^ (k + 1) * Q * A ^ (k + 1)).PosSemidef := by
    refine isClosed_setOfPred_posSemidef.mem_of_tendsto
      ((summable_nat_add_iff 1).mpr hf).hasSum (Eventually.of_forall fun s ↦ ?_)
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero
      fun k _ ↦ term_posSemidef hQ.posSemidef (k + 1)
  exact hQ.add_posSemidef htail

/-- `steinSeries A` is order-preserving with respect to the Loewner order when `A` is
asymptotically stable. -/
theorem steinSeries_mono {A X Y : Matrix (Fin n) (Fin n) ℂ}
    (hA : isDiscreteAsympStable A) (hYX : Y ≤ X) :
    steinSeries A Y ≤ steinSeries A X := by
  rw [Matrix.le_iff] at hYX ⊢
  have hsub : steinSeries A X - steinSeries A Y = steinSeries A (X - Y) := by
    rw [steinSeries_def, steinSeries_def, steinSeries_def,
      ← (summable_steinSeries hA X).tsum_sub (summable_steinSeries hA Y)]
    exact tsum_congr fun k ↦ by simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact posSemidef_steinSeries hA hYX

open scoped Matrix.Norms.L2Operator in
/-- When `A` is discrete-time asymptotically stable, `steinOp A (steinSeries A Q) = Q`. -/
theorem steinOp_steinSeries {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : isDiscreteAsympStable A) (Q : Matrix (Fin n) (Fin n) ℂ) :
    steinOp A (steinSeries A Q) = Q := by
  have hf := summable_steinSeries hA Q
  have hmul : Aᴴ * steinSeries A Q * A = ∑' k : ℕ, (Aᴴ) ^ (k + 1) * Q * A ^ (k + 1) := by
    rw [steinSeries_def, Matrix.mul_assoc, ← hf.tsum_mul_right A,
      ← (hf.mul_right A).tsum_mul_left Aᴴ]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ' (Aᴴ) k, pow_succ A k]
    simp only [Matrix.mul_assoc]
  have hsplit := hf.tsum_eq_zero_add
  simp only [pow_zero, Matrix.one_mul, Matrix.mul_one] at hsplit
  rw [steinOp_def, hmul, steinSeries_def, hsplit, add_sub_cancel_right]

open scoped Matrix.Norms.L2Operator in
/-- When `A` is discrete-time asymptotically stable, `steinSeries A (steinOp A X) = X`. -/
theorem steinSeries_steinOp {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : isDiscreteAsympStable A) (X : Matrix (Fin n) (Fin n) ℂ) :
    steinSeries A (steinOp A X) = X := by
  obtain ⟨C, r, _, hr0, hr1, hbound⟩ := exists_geom_bound_of_isDiscreteAsympStable hA
  have htend_zero : Tendsto (fun N : ℕ ↦ (Aᴴ) ^ N * X * A ^ N) atTop (𝓝 0) :=
    squeeze_zero_norm (hbound X) <| by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) (by nlinarith)).const_mul _
  have htel (N : ℕ) :
      ∑ k ∈ Finset.range N, (Aᴴ) ^ k * steinOp A X * A ^ k = X - (Aᴴ) ^ N * X * A ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, steinOp_def, Matrix.mul_sub, Matrix.sub_mul,
        pow_succ (Aᴴ) N, pow_succ' A N]
      simp only [Matrix.mul_assoc]
      abel
  have hhas : HasSum (fun k : ℕ ↦ (Aᴴ) ^ k * steinOp A X * A ^ k) X := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · simp_rw [htel]
      simpa only [sub_zero] using tendsto_const_nhds.sub htend_zero
    · exact summable_norm_steinSeries hA (steinOp A X)
  rw [steinSeries_def, hhas.tsum_eq]

end SteinSeries

/-! ### 2. Stein Operator Inertia and Unimodular Nullity (`\label{op}`) -/

section SteinInertia

variable {n : ℕ}

private lemma re_dotProduct_pos_of_posDef {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef)
    {v : Fin n → ℂ} (hv : v ≠ 0) : 0 < (star v ⬝ᵥ (M *ᵥ v)).re := by
  have h := hM.re_dotProduct_pos hv
  change 0 < (star v ⬝ᵥ (M *ᵥ v)).re at h
  exact h

private lemma re_dotProduct_nonneg_of_posSemidef {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (v : Fin n → ℂ) : 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re := by
  have h := hM.re_dotProduct_nonneg v
  change 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re at h
  exact h

private lemma sub_algebraMap_mulVec (B : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (v : Fin n → ℂ) :
    (B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) *ᵥ v = B *ᵥ v - μ • v := by
  rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma star_dotProduct_conjTranspose_mul_mul_mulVec {A X : Matrix (Fin n) (Fin n) ℂ}
    (u w : Fin n → ℂ) :
    star u ⬝ᵥ ((Aᴴ * X * A) *ᵥ w) = star (A *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ w)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

private lemma dotProduct_steinOp_eigenvector {A X : Matrix (Fin n) (Fin n) ℂ}
    {v : Fin n → ℂ} {μ : ℂ} (hv : A *ᵥ v = μ • v) :
    star v ⬝ᵥ (steinOp A X *ᵥ v) = ((1 - ‖μ‖ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (X *ᵥ v)) := by
  have hnorm : μ * star μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [steinOp_def, Matrix.sub_mulVec, dotProduct_sub,
    star_dotProduct_conjTranspose_mul_mul_mulVec, hv, star_smul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hnorm]
  push_cast
  ring

private lemma jordanIndex_le_one_of_ker_sq_le {B : Matrix (Fin n) (Fin n) ℂ} {ν : ℂ}
    (hsq : LinearMap.ker (((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν) ^ 2).mulVecLin) ≤
      LinearMap.ker ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν).mulVecLin)) :
    jordanIndex B ν ≤ 1 := by
  rw [jordanIndex_le_one_iff]
  let N := B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) ν
  intro k hk
  apply le_antisymm
  · induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · rw [pow_one]
      · intro x hx
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
        have hstep : N *ᵥ x ∈ LinearMap.ker ((N ^ m).mulVecLin) := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_succ]
          exact hx
        have hNx : N *ᵥ x ∈ LinearMap.ker N.mulVecLin := ih (Nat.pos_of_ne_zero hm) hstep
        have hx2 : x ∈ LinearMap.ker ((N ^ 2).mulVecLin) := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sq, ← Matrix.mulVec_mulVec]
          exact hNx
        exact hsq hx2
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, pow_add, pow_one, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

open scoped Matrix.Norms.L2Operator NNReal in
/-- **Lemma `\ref{op}` (1)**: There exists a positive definite matrix `X₀` with
`steinOp A X₀` positive definite if and only if `A` is discrete-time asymptotically stable. -/
theorem steinOp_posDef_iff_isDiscreteAsympStable {A : Matrix (Fin n) (Fin n) ℂ} :
    (∃ X₀ : Matrix (Fin n) (Fin n) ℂ, X₀.PosDef ∧ (steinOp A X₀).PosDef) ↔
      isDiscreteAsympStable A := by
  constructor
  · rintro ⟨X₀, hX₀, hS⟩
    rw [isDiscreteAsympStable_iff]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Subsingleton.elim A 0, spectrum.spectralRadius_zero]
      exact zero_lt_one
    · have : NeZero n := ⟨hn.ne'⟩
      refine spectrum.spectralRadius_lt_of_forall_lt A (r := 1) fun μ hμ ↦ ?_
      obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      have hposS := re_dotProduct_pos_of_posDef hS hv_ne
      have hposX := re_dotProduct_pos_of_posDef hX₀ hv_ne
      rw [dotProduct_steinOp_eigenvector hv_eig, Complex.re_ofReal_mul] at hposS
      have h1 : 0 < 1 - ‖μ‖ ^ 2 := pos_of_mul_pos_left hposS hposX.le
      have hlt : ‖μ‖ < 1 := by by_contra! hge; nlinarith [norm_nonneg μ]
      exact_mod_cast hlt
  · intro hA
    refine ⟨steinSeries A 1, posDef_steinSeries hA PosDef.one, ?_⟩
    rw [steinOp_steinSeries hA 1]
    exact PosDef.one

private lemma steinOp_shifted_genEigenvector {A X₀ : Matrix (Fin n) (Fin n) ℂ}
    (hX₀ : X₀.IsHermitian) {μ : ℂ} (hnorm : ‖μ‖ = 1) {v w : Fin n → ℂ}
    (hAw : A *ᵥ w = μ • w + v) :
    (star w ⬝ᵥ (steinOp A X₀ *ᵥ w)).re =
      -2 * (μ * (star v ⬝ᵥ (X₀ *ᵥ w))).re - (star v ⬝ᵥ (X₀ *ᵥ v)).re := by
  have hμ_conj : star μ * μ = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hX_symm : star w ⬝ᵥ (X₀ *ᵥ v) = star (star v ⬝ᵥ (X₀ *ᵥ w)) := by
    rw [star_dotProduct, Matrix.star_mulVec, hX₀.eq, ← Matrix.dotProduct_mulVec]
  have hterm : star μ * (star w ⬝ᵥ (X₀ *ᵥ v)) = star (μ * (star v ⬝ᵥ (X₀ *ᵥ w))) := by
    rw [hX_symm, star_mul', mul_comm]
  have hexp : star w ⬝ᵥ (steinOp A X₀ *ᵥ w) =
      -(star (μ * (star v ⬝ᵥ (X₀ *ᵥ w))) + μ * (star v ⬝ᵥ (X₀ *ᵥ w))) -
        star v ⬝ᵥ (X₀ *ᵥ v) := by
    rw [steinOp_def, Matrix.sub_mulVec, dotProduct_sub,
      star_dotProduct_conjTranspose_mul_mul_mulVec, hAw,
      star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hμ_conj, one_mul, hterm]
    ring
  rw [hexp, Complex.sub_re, Complex.neg_re, Complex.add_re, RCLike.star_def, Complex.conj_re]
  ring

open scoped ENNReal NNReal in
private lemma isDiscreteLyapStable_of_posDef_steinOp_posSemidef {A X₀ : Matrix (Fin n) (Fin n) ℂ}
    (hX₀ : X₀.PosDef) (hS : (steinOp A X₀).PosSemidef) :
    isDiscreteLyapStable A := by
  rw [isDiscreteLyapStable_iff]
  have hspec_le : ∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ 1 := fun μ hμ ↦ by
    obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hnonnegS := re_dotProduct_nonneg_of_posSemidef hS v
    have hposX := re_dotProduct_pos_of_posDef hX₀ hv_ne
    rw [dotProduct_steinOp_eigenvector hv_eig, Complex.re_ofReal_mul] at hnonnegS
    have h1 : 0 ≤ 1 - ‖μ‖ ^ 2 := nonneg_of_mul_nonneg_left hnonnegS hposX
    by_contra! hgt
    nlinarith [norm_nonneg μ]
  refine ⟨?_, fun μ hμ hnorm ↦ ?_⟩
  · rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    have hle : ‖μ‖₊ ≤ (1 : ℝ≥0) := by exact_mod_cast hspec_le μ hμ
    exact ENNReal.coe_le_coe.mpr hle
  · have hne0 : jordanIndex A μ ≠ 0 := fun h0 ↦ (jordanIndex_eq_zero_iff A μ).mp h0 hμ
    have hle1 : jordanIndex A μ ≤ 1 := by
      refine jordanIndex_le_one_of_ker_sq_le fun u hu ↦ ?_
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sq, ← Matrix.mulVec_mulVec] at hu
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      set v : Fin n → ℂ := (A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) *ᵥ u
      by_contra hv_ne
      have hAu : A *ᵥ u = μ • u + v := by
        have h : v = A *ᵥ u - μ • u := sub_algebraMap_mulVec A μ u
        rw [h, add_sub_cancel]
      have hAv : A *ᵥ v = μ • v := sub_eq_zero.mp (by rwa [← sub_algebraMap_mulVec])
      have hα : 0 < (star v ⬝ᵥ (X₀ *ᵥ v)).re := re_dotProduct_pos_of_posDef hX₀ hv_ne
      let c : ℝ := (μ * (star v ⬝ᵥ (X₀ *ᵥ u))).re
      let R : ℝ := (-c + 1) / (star v ⬝ᵥ (X₀ *ᵥ v)).re
      let t : ℂ := (R : ℂ) * star μ
      have hμ_conj : μ * star μ = 1 := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
        norm_num
      have hAw : A *ᵥ (u + t • v) = μ • (u + t • v) + v := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAu, hAv, smul_add, smul_comm μ t v]
        abel
      have hre_nonneg := re_dotProduct_nonneg_of_posSemidef hS (u + t • v)
      rw [steinOp_shifted_genEigenvector hX₀.isHermitian hnorm hAw] at hre_nonneg
      have hvw : μ * (star v ⬝ᵥ (X₀ *ᵥ (u + t • v))) =
          μ * (star v ⬝ᵥ (X₀ *ᵥ u)) + (R : ℂ) * (star v ⬝ᵥ (X₀ *ᵥ v)) := by
        dsimp only [t]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
          mul_add, ← mul_assoc, ← mul_assoc, mul_right_comm μ (R : ℂ) (star μ), hμ_conj, one_mul]
      rw [hvw, Complex.add_re, Complex.re_ofReal_mul] at hre_nonneg
      have hR_mul : R * (star v ⬝ᵥ (X₀ *ᵥ v)).re = -c + 1 := div_mul_cancel₀ (-c + 1) hα.ne'
      linarith
    omega

private lemma roots_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C (f a))).roots = s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne : (Polynomial.X - Polynomial.C (f a)) *
        ∏ b ∈ s, (Polynomial.X - Polynomial.C (f b)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun b _ ↦ Polynomial.X_sub_C_ne_zero _)
    rw [Finset.prod_insert ha, Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, ih,
      Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.singleton_add]

private lemma card_filter_roots_jordanNormalMatrix {p : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ i, r i = n) :
    ((Matrix.jordanNormalMatrix r μ hsum).charpoly.roots.filter (fun z : ℂ ↦ ‖z‖ = 1)).card =
      ∑ i ∈ Finset.univ.filter (fun i ↦ ‖μ i‖ = 1), r i := by
  classical
  have htri : (Matrix.jordanNormalMatrix r μ hsum).charmatrix.IsUpperTriangular := fun a b hba ↦ by
    have hab : a ≠ b := ne_of_gt hba
    rw [Matrix.charmatrix_apply_ne _ a b hab,
      Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum hba, map_zero, neg_zero]
  have hchar : (Matrix.jordanNormalMatrix r μ hsum).charpoly =
      ∏ a : Fin n, (Polynomial.X - Polynomial.C (Matrix.jordanNormalMatrix r μ hsum a a)) := by
    change (Matrix.jordanNormalMatrix r μ hsum).charmatrix.det = _
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_congr rfl fun a _ ↦ Matrix.charmatrix_apply_eq _ a
  rw [hchar, roots_prod_X_sub_C, Multiset.filter_map, Multiset.card_map]
  change (Finset.univ.filter
    (fun a : Fin n ↦ ‖Matrix.jordanNormalMatrix r μ hsum a a‖ = 1)).card = _
  rw [Finset.card_filter]
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag (k : Fin (r i)) :
      Matrix.jordanNormalMatrix r μ hsum (e ⟨i, k⟩) (e ⟨i, k⟩) = μ i := by
    change Matrix.jordanNormalMatrix r μ hsum (Fin.cast hsum (finSigmaFinEquiv ⟨i, k⟩))
      (Fin.cast hsum (finSigmaFinEquiv ⟨i, k⟩)) = μ i
    rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]
  simp_rw [hdiag]
  by_cases hnorm : ‖μ i‖ = 1 <;> simp [hnorm]

private lemma steinOp_conj_units {A B : Matrix (Fin n) (Fin n) ℂ}
    {P : (Matrix (Fin n) (Fin n) ℂ)ˣ} (hP : P.val * A * P.inv = B)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    steinOp B ((P.inv)ᴴ * X * P.inv) = (P.inv)ᴴ * steinOp A X * P.inv := by
  have h1 : (P.val)ᴴ * (P.inv)ᴴ = 1 := by
    rw [← conjTranspose_mul, P.inv_val, conjTranspose_one]
  rw [steinOp_def, steinOp_def, ← hP]
  simp only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  congr 1
  calc (P.inv)ᴴ * (Aᴴ * ((P.val)ᴴ * ((P.inv)ᴴ * (X * (P.inv * (P.val * (A * P.inv)))))))
      = (P.inv)ᴴ * (Aᴴ * (((P.val)ᴴ * (P.inv)ᴴ) * (X * ((P.inv * P.val) * (A * P.inv))))) := by
        simp only [Matrix.mul_assoc]
    _ = (P.inv)ᴴ * (Aᴴ * (X * (A * P.inv))) := by
        rw [h1, P.inv_val, Matrix.one_mul, Matrix.one_mul]

private lemma finrank_ker_conjTranspose_units_mul {M : Matrix (Fin n) (Fin n) ℂ}
    (Q : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Module.finrank ℂ (LinearMap.ker ((Q.val)ᴴ * M * Q.val).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker M.mulVecLin) := by
  have hQ_left : (Q.inv)ᴴ * (Q.val)ᴴ = 1 := by
    rw [← conjTranspose_mul, Q.val_inv, conjTranspose_one]
  have hmem (v : Fin n → ℂ) :
      v ∈ LinearMap.ker ((Q.val)ᴴ * M * Q.val).mulVecLin ↔
        Q.val *ᵥ v ∈ LinearMap.ker M.mulVecLin := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have h0 := congrArg ((Q.inv)ᴴ *ᵥ ·) hv
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mul_assoc (Q.val)ᴴ M Q.val,
        ← Matrix.mul_assoc (Q.inv)ᴴ (Q.val)ᴴ _, hQ_left, Matrix.one_mul,
        ← Matrix.mulVec_mulVec] at h0
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero]
  let e : LinearMap.ker ((Q.val)ᴴ * M * Q.val).mulVecLin ≃ₗ[ℂ] LinearMap.ker M.mulVecLin :=
    { toFun := fun v ↦ ⟨Q.val *ᵥ v.1, (hmem v.1).mp v.2⟩
      invFun := fun w ↦ ⟨Q.inv *ᵥ w.1, (hmem _).mpr
        (by rw [Matrix.mulVec_mulVec, Q.val_inv, Matrix.one_mulVec]; exact w.2)⟩
      left_inv := fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
      right_inv := fun w ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
      map_add' := fun u v ↦ Subtype.ext (Matrix.mulVec_add _ u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (Matrix.mulVec_smul _ c v.1) }
  exact e.finrank_eq

open scoped ENNReal NNReal in
private lemma jnf_block_spec_of_isDiscreteLyapStable {A : Matrix (Fin n) (Fin n) ℂ}
    (hLyap : isDiscreteLyapStable A) {p : ℕ} {r : Fin p → ℕ} {μ : Fin p → ℂ}
    {hsum : ∑ i, r i = n} (hr : ∀ i, 0 < r i)
    (hsim : Matrix.IsSimilar A (Matrix.jordanNormalMatrix r μ hsum)) (i : Fin p) :
    μ i ∈ spectrum ℂ A ∧ ‖μ i‖ ≤ 1 ∧ (‖μ i‖ = 1 → r i = 1) := by
  have hmem : μ i ∈ spectrum ℂ A := by
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    change Module.End.HasEigenvalue A.mulVecLin (μ i)
    rw [hsim.hasEigenvalue_iff (μ i), Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr]
    exact ⟨i, rfl⟩
  rw [isDiscreteLyapStable_iff] at hLyap
  have hle : ‖μ i‖ ≤ 1 := by
    by_contra! hgt
    have hgt' : (1 : ℝ≥0∞) < (‖μ i‖₊ : ℝ≥0∞) := by
      have h1 : (1 : ℝ≥0) < ‖μ i‖₊ := by exact_mod_cast hgt
      exact_mod_cast h1
    exact hmem (spectrum.mem_resolventSet_of_spectralRadius_lt (hLyap.1.trans_lt hgt'))
  refine ⟨hmem, hle, fun hnorm ↦ ?_⟩
  have hind := hLyap.2 (μ i) hmem hnorm
  rw [IsSimilar.jordanIndex_eq hsim (μ i), jordanIndex_jordanNormalMatrix r μ hsum (μ i)] at hind
  have hi_mem : i ∈ Finset.univ.filter (fun k ↦ μ k = μ i) := by simp
  have hri_le : r i ≤ 1 := hind ▸ Finset.le_sup hi_mem
  have hri_pos := hr i
  omega

/-- **Lemma `\ref{op}` (2), universal nullity lower bound**: For any positive definite `X₀` with
`steinOp A X₀` positive semidefinite, the algebraic multiplicity of unimodular eigenvalues of `A`
is at most the nullity of `steinOp A X₀`. -/
theorem card_unimodular_charpoly_roots_le_nullity_steinOp {A X₀ : Matrix (Fin n) (Fin n) ℂ}
    (hX₀ : X₀.PosDef) (hS : (steinOp A X₀).PosSemidef) :
    (A.charpoly.roots.filter (fun z : ℂ ↦ ‖z‖ = 1)).card ≤
      Module.finrank ℂ (LinearMap.ker (steinOp A X₀).mulVecLin) := by
  classical
  have hLyap := isDiscreteLyapStable_of_posDef_steinOp_posSemidef hX₀ hS
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsim
  let Y₀ : Matrix (Fin n) (Fin n) ℂ := (P.inv)ᴴ * X₀ * P.inv
  have hSJ_eq := steinOp_conj_units hP X₀
  have hSJ : (steinOp (Matrix.jordanNormalMatrix r μ hsum) Y₀).PosSemidef := by
    rw [hSJ_eq]
    exact hS.conjTranspose_mul_mul_same P⁻¹.val
  have hnull_eq : Module.finrank ℂ
      (LinearMap.ker (steinOp (Matrix.jordanNormalMatrix r μ hsum) Y₀).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (steinOp A X₀).mulVecLin) := by
    rw [hSJ_eq]
    exact finrank_ker_conjTranspose_units_mul P⁻¹
  rw [hsim.charpoly_eq, card_filter_roots_jordanNormalMatrix r μ hsum, ← hnull_eq]
  let U : Finset (Fin p) := Finset.univ.filter (fun i ↦ ‖μ i‖ = 1)
  have hr_one : ∀ i ∈ U, r i = 1 := fun i hi ↦
    (jnf_block_spec_of_isDiscreteLyapStable hLyap hr hsim i).2.2 (Finset.mem_filter.mp hi).2
  have hsum_eq_card : ∑ i ∈ U, r i = Fintype.card U := by
    rw [Fintype.card_coe, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl hr_one
  rw [hsum_eq_card]
  let idx : U → Fin n := fun i ↦ Fin.cast hsum (finSigmaFinEquiv ⟨i.1, ⟨0, hr i.1⟩⟩)
  have hidx_inj : Function.Injective idx := fun i j hij ↦
    Subtype.ext (congrArg Sigma.fst ((finSigmaFinEquiv.trans (finCongr hsum)).injective hij))
  let v : U → Fin n → ℂ := fun i ↦ Pi.single (idx i) 1
  have hv_ker (i : U) : v i ∈
      LinearMap.ker (steinOp (Matrix.jordanNormalMatrix r μ hsum) Y₀).mulVecLin := by
    have hi_norm : ‖μ i.1‖ = 1 := (Finset.mem_filter.mp i.2).2
    have hi_r : r i.1 = 1 := hr_one i.1 i.2
    have hJv : Matrix.jordanNormalMatrix r μ hsum *ᵥ v i = μ i.1 • v i := by
      ext a
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul]
      obtain ⟨⟨k, l⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective a
      by_cases hk : k = i.1
      · subst hk
        have hl0 : l = ⟨0, hr i.1⟩ := Fin.ext (by have := l.isLt; omega)
        subst hl0
        change Matrix.jordanNormalMatrix r μ hsum (idx i) (idx i) = μ i.1 * v i (idx i)
        simp only [idx, v, Matrix.jordanNormalMatrix_apply_same,
          Matrix.upperJordanBlock_apply_diag, Pi.single_eq_same, mul_one]
      · have hne : (finSigmaFinEquiv.trans (finCongr hsum)) ⟨k, l⟩ ≠ idx i := fun h ↦
          hk (congrArg Sigma.fst ((finSigmaFinEquiv.trans (finCongr hsum)).injective h))
        dsimp only [v]
        rw [Pi.single_eq_of_ne hne, mul_zero]
        exact Matrix.jordanNormalMatrix_apply_ne r μ hsum hk l ⟨0, hr i.1⟩
    have hdot0 : star (v i) ⬝ᵥ (steinOp (Matrix.jordanNormalMatrix r μ hsum) Y₀ *ᵥ v i) = 0 := by
      rw [dotProduct_steinOp_eigenvector hJv, hi_norm]
      norm_num
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hSJ.dotProduct_mulVec_zero_iff.mp hdot0
  have hv_ind : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have h := congrFun hc (idx i)
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hji
      rw [Pi.single_eq_of_ne (fun heq ↦ hji (hidx_inj heq.symm)), mul_zero]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i))
  have hdim := Submodule.finrank_mono
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv_ker))
  rwa [finrank_span_eq_card hv_ind] at hdim

private lemma conjTranspose_sigmaBlockDiag {p m : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = m)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) :
    (Matrix.sigmaBlockDiag r hsum B)ᴴ = Matrix.sigmaBlockDiag r hsum (fun i ↦ (B i)ᴴ) := by
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin m := finSigmaFinEquiv.trans (finCongr hsum)
  ext a b
  obtain ⟨⟨i₁, k₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨i₂, k₂⟩, rfl⟩ := e.surjective b
  by_cases hi : i₁ = i₂
  · subst hi
    change star (Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, k₂⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, k₁⟩))) =
      Matrix.sigmaBlockDiag r hsum (fun i ↦ (B i)ᴴ) (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, k₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, k₂⟩))
    rw [Matrix.sigmaBlockDiag_apply_same, Matrix.sigmaBlockDiag_apply_same, conjTranspose_apply]
  · change star (Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i₂, k₂⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, k₁⟩))) =
      Matrix.sigmaBlockDiag r hsum (fun i ↦ (B i)ᴴ) (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, k₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i₂, k₂⟩))
    rw [Matrix.sigmaBlockDiag_apply_ne r hsum B (Ne.symm hi), star_zero,
      Matrix.sigmaBlockDiag_apply_ne r hsum _ hi]

private lemma dotProduct_sigmaBlockDiag_mulVec {p m : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = m)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) (x : Fin m → ℂ) :
    star x ⬝ᵥ (Matrix.sigmaBlockDiag r hsum B *ᵥ x) =
      ∑ i : Fin p,
        star (fun k ↦ x (Fin.cast hsum (finSigmaFinEquiv ⟨i, k⟩))) ⬝ᵥ
          (B i *ᵥ fun k ↦ x (Fin.cast hsum (finSigmaFinEquiv ⟨i, k⟩))) := by
  let e : (Σ i : Fin p, Fin (r i)) ≃ Fin m := finSigmaFinEquiv.trans (finCongr hsum)
  rw [dotProduct, ← e.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  simp only [Pi.star_apply]
  congr 1
  rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    change Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i, k₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨i, k₂⟩)) * _ = _
    rw [Matrix.sigmaBlockDiag_apply_same]; rfl
  · intro j _ hji
    refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
    change Matrix.sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨i, k₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨j, k₂⟩)) * _ = 0
    rw [Matrix.sigmaBlockDiag_apply_ne r hsum B hji.symm, zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i))

private lemma posSemidef_sigmaBlockDiag {p m : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = m)
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ} (hB : ∀ i, (B i).PosSemidef) :
    (Matrix.sigmaBlockDiag r hsum B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_sigmaBlockDiag]
    exact congrArg (Matrix.sigmaBlockDiag r hsum) (funext fun i ↦ (hB i).isHermitian.eq)
  · rw [dotProduct_sigmaBlockDiag_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ (hB i).dotProduct_mulVec_nonneg _

private lemma posDef_sigmaBlockDiag {p m : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = m)
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ} (hB : ∀ i, (B i).PosDef) :
    (Matrix.sigmaBlockDiag r hsum B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_sigmaBlockDiag]
    exact congrArg (Matrix.sigmaBlockDiag r hsum) (funext fun i ↦ (hB i).isHermitian.eq)
  · rw [dotProduct_sigmaBlockDiag_mulVec]
    have hex : ∃ i : Fin p, (fun k ↦ x (Fin.cast hsum (finSigmaFinEquiv ⟨i, k⟩))) ≠ 0 := by
      by_contra! hall
      exact hx (funext fun a ↦ by
        obtain ⟨⟨i, k⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective a
        exact congrFun (hall i) k)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ (hB i).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, (hB i₀).dotProduct_mulVec_pos hi₀⟩

open scoped Matrix.Norms.L2Operator NNReal in
private lemma isDiscreteAsympStable_upperJordanBlock (m : ℕ) {a : ℂ} (ha : ‖a‖ < 1) :
    isDiscreteAsympStable (Matrix.upperJordanBlock m a) := by
  rw [isDiscreteAsympStable_iff]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim (Matrix.upperJordanBlock 0 a) 0, spectrum.spectralRadius_zero]
    exact zero_lt_one
  · have : NeZero m := ⟨hm.ne'⟩
    refine spectrum.spectralRadius_lt_of_forall_lt (Matrix.upperJordanBlock m a) (r := 1)
      fun ν hν ↦ ?_
    have hνa : a = ν := by
      by_contra hne
      exact hν (IsUnit.sub_iff.mp (Matrix.isUnit_upperJordanBlock_sub_of_ne m hne))
    subst hνa
    exact_mod_cast ha

/-- **Lemma `\ref{op}` (2), Appendix nullity attainment**: If `A` is discrete-time Lyapunov
stable, there exists a positive definite matrix `X₀` such that `steinOp A X₀` is positive
semidefinite and its nullity equals the number of unimodular eigenvalues of `A` (counted with
algebraic multiplicity). -/
theorem exists_posDef_steinOp_posSemidef_nullity_eq {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : isDiscreteLyapStable A) :
    ∃ X₀ : Matrix (Fin n) (Fin n) ℂ,
      X₀.PosDef ∧ (steinOp A X₀).PosSemidef ∧
        Module.finrank ℂ (LinearMap.ker (steinOp A X₀).mulVecLin) =
          (A.charpoly.roots.filter (fun z : ℂ ↦ ‖z‖ = 1)).card := by
  classical
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix A
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsim
  let B : ∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) ℂ := fun i ↦
    if ‖μ i‖ = 1 then 1 else steinSeries (Matrix.upperJordanBlock (r i) (μ i)) 1
  have hB_pos (i : Fin p) : (B i).PosDef := by
    dsimp only [B]
    by_cases hnorm : ‖μ i‖ = 1
    · simp only [hnorm, ↓reduceIte]; exact PosDef.one
    · simp only [hnorm, ↓reduceIte]
      have hle := (jnf_block_spec_of_isDiscreteLyapStable hA hr hsim i).2.1
      exact posDef_steinSeries
        (isDiscreteAsympStable_upperJordanBlock (r i) (lt_of_le_of_ne hle hnorm)) PosDef.one
  let S : ∀ i : Fin p, Matrix (Fin (r i)) (Fin (r i)) ℂ := fun i ↦
    steinOp (Matrix.upperJordanBlock (r i) (μ i)) (B i)
  have hS_eval (i : Fin p) : S i = if ‖μ i‖ = 1 then 0 else 1 := by
    dsimp only [S, B]
    by_cases hnorm : ‖μ i‖ = 1
    · simp only [hnorm, ↓reduceIte, steinOp_def, Matrix.mul_one]
      have hri : r i = 1 := (jnf_block_spec_of_isDiscreteLyapStable hA hr hsim i).2.2 hnorm
      ext a b
      have ha : a = ⟨0, hr i⟩ := Fin.ext (by have := a.isLt; omega)
      have hb : b = ⟨0, hr i⟩ := Fin.ext (by have := b.isLt; omega)
      subst ha hb
      rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        Finset.sum_eq_single ⟨0, hr i⟩]
      · rw [conjTranspose_apply, Matrix.upperJordanBlock_apply_diag, RCLike.star_def,
          mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
        norm_num
      · exact fun k _ hk ↦ False.elim (hk (Fin.ext (by have := k.isLt; omega)))
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · simp only [hnorm, ↓reduceIte]
      have hle := (jnf_block_spec_of_isDiscreteLyapStable hA hr hsim i).2.1
      exact steinOp_steinSeries
        (isDiscreteAsympStable_upperJordanBlock (r i) (lt_of_le_of_ne hle hnorm)) 1
  have hS_psd (i : Fin p) : (S i).PosSemidef := by
    rw [hS_eval i]
    by_cases hnorm : ‖μ i‖ = 1
    · simp only [hnorm, ↓reduceIte]; exact PosSemidef.zero
    · simp only [hnorm, ↓reduceIte]; exact PosDef.one.posSemidef
  let Y₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.sigmaBlockDiag r hsum B
  have hY₀_pos : Y₀.PosDef := posDef_sigmaBlockDiag r hsum hB_pos
  have hSJ_eq : steinOp (Matrix.jordanNormalMatrix r μ hsum) Y₀ =
      Matrix.sigmaBlockDiag r hsum S := by
    dsimp only [Y₀]
    rw [steinOp_def, Matrix.jordanNormalMatrix_def, conjTranspose_sigmaBlockDiag,
      ← Matrix.sigmaBlockDiag_mul, ← Matrix.sigmaBlockDiag_mul, ← Matrix.sigmaBlockDiag_sub]
    exact congrArg (Matrix.sigmaBlockDiag r hsum) (funext fun i ↦ (steinOp_def _ _).symm)
  have hSJ_psd : (steinOp (Matrix.jordanNormalMatrix r μ hsum) Y₀).PosSemidef := by
    rw [hSJ_eq]; exact posSemidef_sigmaBlockDiag r hsum hS_psd
  have hP_inv : P⁻¹.val * Matrix.jordanNormalMatrix r μ hsum * P⁻¹.inv = A := by
    change P.inv * Matrix.jordanNormalMatrix r μ hsum * P.val = A
    rw [← hP]; simp [Matrix.mul_assoc]
  let X₀ : Matrix (Fin n) (Fin n) ℂ := (P.val)ᴴ * Y₀ * P.val
  have hX₀_pos : X₀.PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff P.isUnit).mpr hY₀_pos
  have hSA_eq : steinOp A X₀ =
      (P.val)ᴴ * steinOp (Matrix.jordanNormalMatrix r μ hsum) Y₀ * P.val :=
    steinOp_conj_units (P := P⁻¹) hP_inv Y₀
  refine ⟨X₀, hX₀_pos, hSA_eq ▸ hSJ_psd.conjTranspose_mul_mul_same P.val, ?_⟩
  rw [hSA_eq, finrank_ker_conjTranspose_units_mul P, hSJ_eq, Matrix.finrank_ker_sigmaBlockDiag,
    hsim.charpoly_eq, card_filter_roots_jordanNormalMatrix r μ hsum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hnorm : ‖μ i‖ = 1
  · have hSi : S i = 0 := by rw [hS_eval i]; simp only [hnorm, ↓reduceIte]
    simp only [hnorm, ↓reduceIte]
    rw [hSi, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
  · have hSi : S i = 1 := by rw [hS_eval i]; simp only [hnorm, ↓reduceIte]
    simp only [hnorm, ↓reduceIte]
    have hinj : Function.Injective (1 : Matrix (Fin (r i)) (Fin (r i)) ℂ).mulVecLin :=
      Matrix.mulVec_injective_of_isUnit isUnit_one
    rw [hSi, LinearMap.ker_eq_bot.mpr hinj, finrank_bot]

/-- **Lemma `\ref{op}` (2)**: There exists a positive definite matrix `X₀` with
`steinOp A X₀` positive semidefinite if and only if `A` is discrete-time Lyapunov stable. -/
theorem steinOp_posSemidef_iff_isDiscreteLyapStable {A : Matrix (Fin n) (Fin n) ℂ} :
    (∃ X₀ : Matrix (Fin n) (Fin n) ℂ, X₀.PosDef ∧ (steinOp A X₀).PosSemidef) ↔
      isDiscreteLyapStable A := by
  refine ⟨fun ⟨X₀, hX₀, hS⟩ ↦ isDiscreteLyapStable_of_posDef_steinOp_posSemidef hX₀ hS,
    fun hA ↦ ?_⟩
  obtain ⟨X₀, hX₀, hS, -⟩ := exists_posDef_steinOp_posSemidef_nullity_eq hA
  exact ⟨X₀, hX₀, hS⟩

end SteinInertia

/-! ### 3. Signed Stein Equations (`\label{DLMEP}`) -/

section SignedStein

variable {n : ℕ}

/-- **Corollary `\ref{DLMEP}` (1a)**: If `X > 0` and `X - Aᴴ * X * A > 0`, then `A` is
discrete-time asymptotically stable. -/
theorem isDiscreteAsympStable_of_steinSub_posDef {A X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.PosDef) (hS : (X - Aᴴ * X * A).PosDef) :
    isDiscreteAsympStable A :=
  steinOp_posDef_iff_isDiscreteAsympStable.mp ⟨X, hX, by rwa [steinOp_def]⟩

/-- **Corollary `\ref{DLMEP}` (1b)**: If `X > 0` and `X - Aᴴ * X * A ≥ 0`, then `A` is
discrete-time Lyapunov stable. -/
theorem isDiscreteLyapStable_of_steinSub_posSemidef {A X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.PosDef) (hS : (X - Aᴴ * X * A).PosSemidef) :
    isDiscreteLyapStable A :=
  steinOp_posSemidef_iff_isDiscreteLyapStable.mp ⟨X, hX, by rwa [steinOp_def]⟩

private lemma steinAdd_sq_identity {A X Q : Matrix (Fin n) (Fin n) ℂ}
    (hXQ : X + Aᴴ * X * A = Q) :
    X - (A ^ 2)ᴴ * X * (A ^ 2) = Q - Aᴴ * Q * A := by
  rw [← hXQ, sq, conjTranspose_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

open scoped ENNReal in
/-- **Corollary `\ref{DLMEP}` (2a)**: If `X > 0`, `Q > 0`, `X + Aᴴ * X * A = Q`, and
`Q - Aᴴ * Q * A > 0`, then `A` is discrete-time asymptotically stable. -/
theorem isDiscreteAsympStable_of_steinAdd_posDef {A X Q : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.PosDef) (hQ : Q.PosDef) (hXQ : X + Aᴴ * X * A = Q)
    (hS : (Q - Aᴴ * Q * A).PosDef) :
    isDiscreteAsympStable A := by
  have hA2 : isDiscreteAsympStable (A ^ 2) :=
    isDiscreteAsympStable_of_steinSub_posDef hX (by rwa [steinAdd_sq_identity hXQ])
  have hle1 : spectralRadius ℂ A ≤ 1 :=
    (isDiscreteLyapStable_iff.mp (isDiscreteLyapStable_of_steinSub_posSemidef hQ hS.posSemidef)).1
  rw [isDiscreteAsympStable_iff] at hA2 ⊢
  have hsq_lt : (spectralRadius ℂ A) ^ 2 < 1 :=
    (spectrum.spectralRadius_pow_le A 2 (by decide)).trans_lt hA2
  have hne_top : spectralRadius ℂ A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have hreal_sq : (spectralRadius ℂ A).toReal ^ 2 < 1 := by
    have hlt := (ENNReal.toReal_lt_toReal (ENNReal.pow_ne_top hne_top) ENNReal.one_ne_top).mpr
      hsq_lt
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_one] using hlt
  have hreal_lt : (spectralRadius ℂ A).toReal < 1 := by
    by_contra! hge; nlinarith [ENNReal.toReal_nonneg (a := spectralRadius ℂ A)]
  rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hreal_lt

/-- **Corollary `\ref{DLMEP}` (2b)**: If `X > 0`, `Q > 0`, `X + Aᴴ * X * A = Q`, and
`Q - Aᴴ * Q * A ≥ 0`, then `A` is discrete-time Lyapunov stable. -/
theorem isDiscreteLyapStable_of_steinAdd_posSemidef {A X Q : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.PosDef) (hQ : Q.PosDef) (hXQ : X + Aᴴ * X * A = Q)
    (hS : (Q - Aᴴ * Q * A).PosSemidef) :
    isDiscreteLyapStable A := by
  have hA2 : isDiscreteLyapStable (A ^ 2) :=
    isDiscreteLyapStable_of_steinSub_posSemidef hX (by rwa [steinAdd_sq_identity hXQ])
  have hle1 : spectralRadius ℂ A ≤ 1 :=
    (isDiscreteLyapStable_iff.mp (isDiscreteLyapStable_of_steinSub_posSemidef hQ hS)).1
  rw [isDiscreteLyapStable_iff] at hA2 ⊢
  refine ⟨hle1, fun μ hμ hnorm ↦ ?_⟩
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hind2 : jordanIndex (A ^ 2) (μ ^ 2) ≤ 1 :=
    (hA2.2 (μ ^ 2) (spectrum.pow_mem_pow A 2 hμ) (by rw [norm_pow, hnorm, one_pow])).le
  have hker2 := (jordanIndex_le_one_iff (A ^ 2) (μ ^ 2)).mp hind2 2 (by omega)
  have hne0 : jordanIndex A μ ≠ 0 := fun h0 ↦ (jordanIndex_eq_zero_iff A μ).mp h0 hμ
  have hle_ind : jordanIndex A μ ≤ 1 := by
    refine jordanIndex_le_one_of_ker_sq_le fun u hu ↦ ?_
    let N := A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ
    let P := A + algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ
    have hPN : P * N = A ^ 2 - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (μ ^ 2) := by
      dsimp only [P, N]
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Algebra.commutes μ A, sq, map_pow, sq]
      abel
    have hcomm : Commute P N := by
      dsimp only [P, N]
      rw [Commute, SemiconjBy, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, Algebra.commutes μ A]
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu ⊢
    have hu2 : u ∈ LinearMap.ker
        (((A ^ 2 - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (μ ^ 2)) ^ 2).mulVecLin) := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hPN, hcomm.mul_pow,
        ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
    rw [hker2, LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hPN, ← Matrix.mulVec_mulVec] at hu2
    set v : Fin n → ℂ := N *ᵥ u
    have hNv : N *ᵥ v = 0 := by change N *ᵥ (N *ᵥ u) = 0; rwa [Matrix.mulVec_mulVec, ← sq]
    have hAv : A *ᵥ v = μ • v := sub_eq_zero.mp (by rwa [← sub_algebraMap_mulVec])
    have hPv : P *ᵥ v = ((2 : ℂ) * μ) • v := by
      dsimp only [P]
      rw [Matrix.add_mulVec, hAv, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, ← add_smul]
      ring_nf
    rw [hPv] at hu2
    exact (smul_eq_zero.mp hu2).resolve_left (mul_ne_zero two_ne_zero hμ_ne)
  omega

end SignedStein

/-! ### 4. Jordan Canonical Block Rigidity (`\label{op1}`) -/

section JordanRigidity

private lemma posSemidef_diag_re_im {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.PosSemidef) (i : Fin m) : 0 ≤ (M i i).re ∧ (M i i).im = 0 := by
  have h := Complex.le_def.mp (hM.diag_nonneg (i := i))
  exact ⟨by simpa using h.1, (by simpa using h.2 : 0 = (M i i).im).symm⟩

private lemma posSemidef_row_col_eq_zero_of_diag_eq_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.PosSemidef) {i : Fin m} (hi : M i i = 0) (j : Fin m) :
    M i j = 0 ∧ M j i = 0 := by
  let e : Fin m → ℂ := Pi.single i 1
  have hdot : star e ⬝ᵥ (M *ᵥ e) = 0 := by
    have h1 : M *ᵥ e = M.col i := Matrix.mulVec_single_one M i
    have h2 : star e = Pi.single i 1 := by simp [e]
    rw [h1, h2, single_dotProduct, one_mul, Matrix.col_apply, hi]
  have hcol : M *ᵥ e = 0 := hM.dotProduct_mulVec_zero_iff.mp hdot
  have hji : M j i = 0 := by
    have h := congrFun hcol j
    rwa [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at h
  have hij : M i j = 0 := by rw [← hM.isHermitian.apply i j, hji, star_zero]
  exact ⟨hij, hji⟩

private lemma mul_upperJordanBlock_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (a : ℂ)
    (r k : Fin m) :
    (M * Matrix.upperJordanBlock m a) r k =
      M r k * a + if hk : 0 < k.val then M r ⟨k.val - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hk
  · let kp : Fin m := ⟨k.val - 1, by omega⟩
    have hne : kp ≠ k := Fin.ne_of_val_ne (by dsimp [kp]; omega)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ kp⟩)]
    have htail : ∑ x ∈ (Finset.univ.erase k).erase kp,
        M r x * Matrix.upperJordanBlock m a x k = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hxk : x ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        have hxkp : x ≠ kp := Finset.ne_of_mem_erase hx
        have hsup : k.val ≠ x.val + 1 := fun heq ↦ hxkp (Fin.ext (by dsimp [kp]; omega))
        rw [Matrix.upperJordanBlock_apply_of_ne m a hxk hsup, mul_zero]
    rw [htail, add_zero, Matrix.upperJordanBlock_apply_diag,
      Matrix.upperJordanBlock_apply_superdiag m a (by dsimp [kp]; omega), mul_one]
  · rw [Finset.sum_eq_single k]
    · rw [Matrix.upperJordanBlock_apply_diag, add_zero]
    · intro x _ hxk
      rw [Matrix.upperJordanBlock_apply_of_ne m a hxk (by omega), mul_zero]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ k))

private lemma conjTranspose_upperJordanBlock_mul_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (a : ℂ) (i j : Fin m) :
    ((Matrix.upperJordanBlock m a)ᴴ * M) i j =
      star a * M i j + if hi : 0 < i.val then M ⟨i.val - 1, by omega⟩ j else 0 := by
  have h := congrFun₂ (conjTranspose_mul Mᴴ (Matrix.upperJordanBlock m a)) i j
  rw [conjTranspose_conjTranspose] at h
  rw [← h, conjTranspose_apply, mul_upperJordanBlock_apply Mᴴ a j i]
  split_ifs with hi <;> simp [conjTranspose_apply, mul_comm]

private lemma steinOp_upperJordanBlock_diag_of_prefix_zero {m : ℕ} {a : ℂ}
    {X_p : Matrix (Fin m) (Fin m) ℂ} (hX : X_p.PosSemidef) (i : Fin m)
    (hpref : ∀ l : Fin m, l.val < i.val → X_p l l = 0) :
    steinOp (Matrix.upperJordanBlock m a) X_p i i = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * X_p i i := by
  let J := Matrix.upperJordanBlock m a
  have hnorm : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprod : (Jᴴ * X_p * J) i i = ((‖a‖ ^ 2 : ℝ) : ℂ) * X_p i i := by
    rw [Matrix.mul_assoc, conjTranspose_upperJordanBlock_mul_apply (X_p * J) a i i,
      mul_upperJordanBlock_apply X_p a i i]
    split_ifs with hi
    · have hip0 := hpref ⟨i.val - 1, by omega⟩ (by dsimp; omega)
      have hrc1 := posSemidef_row_col_eq_zero_of_diag_eq_zero hX hip0 i
      rw [mul_upperJordanBlock_apply X_p a ⟨i.val - 1, by omega⟩ i]
      simp only [hi, ↓reduceDIte, hrc1.2, hrc1.1, hip0, add_zero, zero_mul]
      calc star a * (X_p i i * a) = (star a * a) * X_p i i := by ring
        _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * X_p i i := by rw [hnorm]
    · simp only [add_zero]
      calc star a * (X_p i i * a) = (star a * a) * X_p i i := by ring
        _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * X_p i i := by rw [hnorm]
  rw [steinOp_apply, Matrix.sub_apply, hprod]
  push_cast
  ring

private lemma steinOp_upperJordanBlock_superdiag_of_prefix_zero {m : ℕ} {a : ℂ}
    {X_p : Matrix (Fin m) (Fin m) ℂ} (hX : X_p.PosSemidef) (i j : Fin m)
    (hij : j.val = i.val + 1) (hpref : ∀ l : Fin m, l.val < i.val → X_p l l = 0) :
    steinOp (Matrix.upperJordanBlock m a) X_p i j =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * X_p i j - star a * X_p i i := by
  let J := Matrix.upperJordanBlock m a
  have hj_pos : 0 < j.val := by omega
  have hjp : (⟨j.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
  have hnorm : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprod : (Jᴴ * X_p * J) i j = ((‖a‖ ^ 2 : ℝ) : ℂ) * X_p i j + star a * X_p i i := by
    rw [Matrix.mul_assoc, conjTranspose_upperJordanBlock_mul_apply (X_p * J) a i j,
      mul_upperJordanBlock_apply X_p a i j]
    simp only [hj_pos, ↓reduceDIte, hjp]
    split_ifs with hi
    · let ip : Fin m := ⟨i.val - 1, by omega⟩
      have hip0 := hpref ip (by dsimp [ip]; omega)
      have hrc_j := (posSemidef_row_col_eq_zero_of_diag_eq_zero hX hip0 j).1
      have hrc_i := (posSemidef_row_col_eq_zero_of_diag_eq_zero hX hip0 i).1
      rw [mul_upperJordanBlock_apply X_p a ip j]
      simp only [hj_pos, ↓reduceDIte, hjp, hrc_j, hrc_i, zero_mul, add_zero]
      calc star a * (X_p i j * a + X_p i i) = (star a * a) * X_p i j + star a * X_p i i := by ring
        _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * X_p i j + star a * X_p i i := by rw [hnorm]
    · simp only [add_zero]
      calc star a * (X_p i j * a + X_p i i) = (star a * a) * X_p i j + star a * X_p i i := by ring
        _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * X_p i j + star a * X_p i i := by rw [hnorm]
  rw [steinOp_apply, Matrix.sub_apply, hprod]
  push_cast
  ring

/-- **Lemma `\ref{op1}` (single Jordan block)**: For `J = Matrix.upperJordanBlock m a` with
`1 ≤ ‖a‖`, `X_p ≥ 0`, and `steinOp J X_p ≥ 0`, we have `steinOp J X_p = 0`; moreover `X_p = 0`
when `1 < ‖a‖`, and `X_p = x • e_m e_mᵀ` (`x ≥ 0`) when `‖a‖ = 1` and `0 < m`. -/
theorem steinOp_upperJordanBlock_posSemidef_classify {m : ℕ} {a : ℂ} (ha : 1 ≤ ‖a‖)
    {X_p : Matrix (Fin m) (Fin m) ℂ} (hX : X_p.PosSemidef)
    (hS : (steinOp (Matrix.upperJordanBlock m a) X_p).PosSemidef) :
    steinOp (Matrix.upperJordanBlock m a) X_p = 0 ∧
      (1 < ‖a‖ → X_p = 0) ∧
      (‖a‖ = 1 → 0 < m →
        ∃ x : ℝ, 0 ≤ x ∧
          X_p = Matrix.of fun i j : Fin m ↦
            if i.val + 1 = m ∧ j.val + 1 = m then (x : ℂ) else 0) := by
  rcases lt_or_eq_of_le ha with hgt | heq
  · have hX_diag (k : ℕ) : ∀ i : Fin m, i.val = k → X_p i i = 0 := by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro i hik
        subst hik
        have hY_ii := steinOp_upperJordanBlock_diag_of_prefix_zero (a := a) hX i
          fun l hl ↦ ih l.val hl l rfl
        have hX_re := posSemidef_diag_re_im hX i
        have hY_nonneg := (posSemidef_diag_re_im hS i).1
        rw [hY_ii, Complex.re_ofReal_mul] at hY_nonneg
        have h1 : 1 - ‖a‖ ^ 2 < 0 := by nlinarith
        have hre0 : (X_p i i).re = 0 := by nlinarith [hX_re.1]
        exact Complex.ext (by simp [hre0]) (by simp [hX_re.2])
    have hX0 : X_p = 0 := Matrix.ext fun i j ↦
      (posSemidef_row_col_eq_zero_of_diag_eq_zero hX (hX_diag i.val i rfl) j).1
    have hY0 : steinOp (Matrix.upperJordanBlock m a) X_p = 0 := by
      rw [steinOp_def, hX0, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
    exact ⟨hY0, fun _ ↦ hX0, fun h1 _ ↦ absurd h1 hgt.ne'⟩
  · have ha_norm : ‖a‖ = 1 := heq.symm
    have ha_ne : star a ≠ 0 := star_ne_zero.mpr fun h0 ↦ by simp [h0] at ha_norm
    have hX_pref (k : ℕ) : ∀ i : Fin m, i.val = k → i.val + 1 < m → X_p i i = 0 := by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro i hik hilt
        subst hik
        have hpref : ∀ l : Fin m, l.val < i.val → X_p l l = 0 := fun l hl ↦
          ih l.val hl l rfl (by omega)
        have hY_ii : steinOp (Matrix.upperJordanBlock m a) X_p i i = 0 := by
          rw [steinOp_upperJordanBlock_diag_of_prefix_zero hX i hpref, ha_norm]; norm_num
        let j : Fin m := ⟨i.val + 1, hilt⟩
        have hY_ij : steinOp (Matrix.upperJordanBlock m a) X_p i j = 0 :=
          (posSemidef_row_col_eq_zero_of_diag_eq_zero hS hY_ii j).1
        have hsup := steinOp_upperJordanBlock_superdiag_of_prefix_zero (a := a) hX i j rfl hpref
        rw [hY_ij, ha_norm] at hsup
        have hmul0 : star a * X_p i i = 0 := by simpa using hsup.symm
        exact (mul_eq_zero.mp hmul0).resolve_left ha_ne
    have hY_diag (i : Fin m) : steinOp (Matrix.upperJordanBlock m a) X_p i i = 0 := by
      have hpref : ∀ l : Fin m, l.val < i.val → X_p l l = 0 := fun l hl ↦
        hX_pref l.val l rfl (by have := i.isLt; omega)
      rw [steinOp_upperJordanBlock_diag_of_prefix_zero hX i hpref, ha_norm]; norm_num
    have hY0 : steinOp (Matrix.upperJordanBlock m a) X_p = 0 := Matrix.ext fun i j ↦
      (posSemidef_row_col_eq_zero_of_diag_eq_zero hS (hY_diag i) j).1
    refine ⟨hY0, fun hgt ↦ absurd ha_norm hgt.ne', fun _ hm ↦ ?_⟩
    let ilast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hnonneg := posSemidef_diag_re_im hX ilast
    refine ⟨(X_p ilast ilast).re, hnonneg.1, Matrix.ext fun i j ↦ ?_⟩
    rw [Matrix.of_apply]
    split_ifs with hlast
    · have hi : i = ilast := Fin.ext (by dsimp [ilast]; omega)
      have hj : j = ilast := Fin.ext (by dsimp [ilast]; omega)
      subst hi hj
      exact Complex.ext (by simp) (by simp [hnonneg.2])
    · rcases not_and_or.mp hlast with hi_ne | hj_ne
      · have hilt : i.val + 1 < m := by have := i.isLt; omega
        exact (posSemidef_row_col_eq_zero_of_diag_eq_zero hX (hX_pref i.val i rfl hilt) j).1
      · have hjlt : j.val + 1 < m := by have := j.isLt; omega
        exact (posSemidef_row_col_eq_zero_of_diag_eq_zero hX (hX_pref j.val j rfl hjlt) i).2

private lemma steinOp_jordanNormalMatrix_submatrix_block {p n : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = n)
    (X_p : Matrix (Fin n) (Fin n) ℂ) (i : Fin p) :
    let emb : Fin (r i) → Fin n := fun k ↦ Fin.cast hsum (finSigmaFinEquiv ⟨i, k⟩)
    (steinOp (Matrix.jordanNormalMatrix r μ hsum) X_p).submatrix emb emb =
      steinOp (Matrix.upperJordanBlock (r i) (μ i)) (X_p.submatrix emb emb) := by
  intro emb
  let e : (Σ j : Fin p, Fin (r j)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  ext k₁ k₂
  rw [Matrix.submatrix_apply, steinOp_apply, steinOp_apply, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.submatrix_apply]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma,
    Finset.sum_eq_single i]
  · rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    change star (Matrix.jordanNormalMatrix r μ hsum (emb l₁) (emb k₁)) *
        (X_p * Matrix.jordanNormalMatrix r μ hsum) (emb l₁) (emb k₂) =
      (Matrix.upperJordanBlock (r i) (μ i))ᴴ k₁ l₁ *
        (X_p.submatrix emb emb * Matrix.upperJordanBlock (r i) (μ i)) l₁ k₂
    rw [conjTranspose_apply]
    dsimp only [emb]
    rw [Matrix.jordanNormalMatrix_apply_same]
    congr 1
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i,
      Matrix.mul_apply]
    · refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
      change X_p (Fin.cast hsum (finSigmaFinEquiv ⟨i, l₁⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨i, l₂⟩)) *
          Matrix.jordanNormalMatrix r μ hsum (Fin.cast hsum (finSigmaFinEquiv ⟨i, l₂⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨i, k₂⟩)) =
        X_p.submatrix emb emb l₁ l₂ * Matrix.upperJordanBlock (r i) (μ i) l₂ k₂
      rw [Matrix.submatrix_apply, Matrix.jordanNormalMatrix_apply_same]
    · intro j₂ _ hj₂
      refine Finset.sum_eq_zero fun l₂ _ ↦ ?_
      change _ * Matrix.jordanNormalMatrix r μ hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨j₂, l₂⟩))
          (Fin.cast hsum (finSigmaFinEquiv ⟨i, k₂⟩)) = 0
      rw [Matrix.jordanNormalMatrix_apply_ne r μ hsum hj₂, mul_zero]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i))
  · intro j₁ _ hj₁
    refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
    change star (Matrix.jordanNormalMatrix r μ hsum
        (Fin.cast hsum (finSigmaFinEquiv ⟨j₁, l₁⟩)) (emb k₁)) * _ = 0
    dsimp only [emb]
    rw [Matrix.jordanNormalMatrix_apply_ne r μ hsum hj₁, star_zero, zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i))

/-- **Lemma `\ref{op1}` (1), multi-block Jordan normal matrix**: If `J` is a Jordan normal matrix
with `∀ i, 1 ≤ ‖μ i‖`, `X_p ≥ 0`, and `steinOp J X_p ≥ 0`, then `steinOp J X_p = 0`. -/
theorem steinOp_jordanNormalMatrix_eq_zero_of_posSemidef {p n : ℕ}
    {r : Fin p → ℕ} {μ : Fin p → ℂ} {hsum : ∑ i, r i = n} (hμ : ∀ i, 1 ≤ ‖μ i‖)
    {X_p : Matrix (Fin n) (Fin n) ℂ} (hX : X_p.PosSemidef)
    (hS : (steinOp (Matrix.jordanNormalMatrix r μ hsum) X_p).PosSemidef) :
    steinOp (Matrix.jordanNormalMatrix r μ hsum) X_p = 0 := by
  have hdiag (a : Fin n) : steinOp (Matrix.jordanNormalMatrix r μ hsum) X_p a a = 0 := by
    obtain ⟨⟨i, k⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective a
    let emb : Fin (r i) → Fin n := fun l ↦ Fin.cast hsum (finSigmaFinEquiv ⟨i, l⟩)
    have hsub_S : (steinOp (Matrix.upperJordanBlock (r i) (μ i))
        (X_p.submatrix emb emb)).PosSemidef := by
      rw [← steinOp_jordanNormalMatrix_submatrix_block r μ hsum X_p i]
      exact hS.submatrix emb
    have h0 := (steinOp_upperJordanBlock_posSemidef_classify (hμ i) (hX.submatrix emb) hsub_S).1
    rw [← steinOp_jordanNormalMatrix_submatrix_block r μ hsum X_p i] at h0
    exact congrFun₂ h0 k k
  exact Matrix.ext fun a b ↦ (posSemidef_row_col_eq_zero_of_diag_eq_zero hS (hdiag a) b).1

/-- **Lemma `\ref{op1}` (2), unstable block vanishing**: For any block `i` of a Jordan normal
matrix `J` with `1 < ‖μ i‖`, if `X_p ≥ 0` and `steinOp J X_p ≥ 0`, then every row and column of
`X_p` indexed by block `i` vanishes. -/
theorem jordanNormalMatrix_block_eq_zero_of_norm_gt_one {p n : ℕ}
    {r : Fin p → ℕ} {μ : Fin p → ℂ} {hsum : ∑ i, r i = n} {i : Fin p} (hi : 1 < ‖μ i‖)
    {X_p : Matrix (Fin n) (Fin n) ℂ} (hX : X_p.PosSemidef)
    (hS : (steinOp (Matrix.jordanNormalMatrix r μ hsum) X_p).PosSemidef)
    (k : Fin (r i)) (b : Fin n) :
    X_p (Fin.cast hsum (finSigmaFinEquiv ⟨i, k⟩)) b = 0 ∧
      X_p b (Fin.cast hsum (finSigmaFinEquiv ⟨i, k⟩)) = 0 := by
  let emb : Fin (r i) → Fin n := fun l ↦ Fin.cast hsum (finSigmaFinEquiv ⟨i, l⟩)
  have hsub_S : (steinOp (Matrix.upperJordanBlock (r i) (μ i))
      (X_p.submatrix emb emb)).PosSemidef := by
    rw [← steinOp_jordanNormalMatrix_submatrix_block r μ hsum X_p i]
    exact hS.submatrix emb
  have hblk0 :=
    (steinOp_upperJordanBlock_posSemidef_classify hi.le (hX.submatrix emb) hsub_S).2.1 hi
  exact posSemidef_row_col_eq_zero_of_diag_eq_zero hX (congrFun₂ hblk0 k k) b

/-- **Lemma `\ref{op1}` (2), strictly unstable Jordan normal matrix**: If `J` is a Jordan normal
matrix with `∀ i, 1 < ‖μ i‖`, `X_p ≥ 0`, and `steinOp J X_p ≥ 0`, then `X_p = 0`. -/
theorem eq_zero_of_steinOp_jordanNormalMatrix_posSemidef_of_one_lt {p n : ℕ}
    {r : Fin p → ℕ} {μ : Fin p → ℂ} {hsum : ∑ i, r i = n} (hμ : ∀ i, 1 < ‖μ i‖)
    {X_p : Matrix (Fin n) (Fin n) ℂ} (hX : X_p.PosSemidef)
    (hS : (steinOp (Matrix.jordanNormalMatrix r μ hsum) X_p).PosSemidef) :
    X_p = 0 := by
  ext a b
  obtain ⟨⟨i, k⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective a
  exact (jordanNormalMatrix_block_eq_zero_of_norm_gt_one (hμ i) hX hS k b).1

end JordanRigidity

/-! ### 5. Stability of Positive Definite DARE Solutions (Section 3.1, lines 674–681) -/

section DareStability

variable {n : ℕ}

private lemma steinOp_closedLoop_of_dareSol {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hX : X.PosSemidef) (hsol : dareOp A G H X = X) :
    steinOp (closedLoop A G X) X =
      H + (X * closedLoop A G X)ᴴ * G * (X * closedLoop A G X) := by
  have hU : IsUnit (1 + G * X) := one_add_mul_posSemidef_isUnit hG hX
  have hid := sub_dareOp_eq_steinOp_closedLoop (A := A) (H := H) hG.isHermitian hX.isHermitian hU
  rw [hsol, sub_self] at hid
  have hmul : (X * closedLoop A G X)ᴴ * G * (X * closedLoop A G X) =
      (closedLoop A G X)ᴴ * X * G * X * closedLoop A G X := by
    rw [conjTranspose_mul, hX.isHermitian.eq]
    simp only [Matrix.mul_assoc]
  rw [hmul]
  calc steinOp (closedLoop A G X) X
      = (steinOp (closedLoop A G X) X - H -
          (closedLoop A G X)ᴴ * X * G * X * closedLoop A G X) +
        (H + (closedLoop A G X)ᴴ * X * G * X * closedLoop A G X) := by abel
    _ = H + (closedLoop A G X)ᴴ * X * G * X * closedLoop A G X := by rw [← hid, zero_add]

/-- **Theorem (Section 3.1, Lyapunov stability of PD DARE solutions)**: Under `G ≥ 0` and `H ≥ 0`,
every positive definite solution `X` of `dareOp A G H X = X` has discrete-time Lyapunov stable
closed-loop matrix `closedLoop A G X`. -/
theorem posDef_dareSol_isDiscreteLyapStable {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hsol : dareOp A G H X = X) :
    isDiscreteLyapStable (closedLoop A G X) := by
  refine steinOp_posSemidef_iff_isDiscreteLyapStable.mp ⟨X, hX, ?_⟩
  rw [steinOp_closedLoop_of_dareSol hG hX.posSemidef hsol]
  exact hH.add (hG.conjTranspose_mul_mul_same (X * closedLoop A G X))

/-- **Theorem (Section 3.1, almost stabilizing PD DARE solutions)**: Under `G ≥ 0` and `H ≥ 0`,
every positive definite solution `X` of `dareOp A G H X = X` is almost stabilizing. -/
theorem posDef_dareSol_isAlmostStabilizing {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hX : X.PosDef) (hsol : dareOp A G H X = X) :
    isAlmostStabilizing A G H X := by
  have hLyap := posDef_dareSol_isDiscreteLyapStable hG hH hX hsol
  rw [isDiscreteLyapStable_iff] at hLyap
  rw [isAlmostStabilizing_iff]
  exact ⟨hX.isHermitian, one_add_mul_posSemidef_isUnit hG hX.posSemidef, hsol, hLyap.1⟩

/-- **Theorem (Section 3.1, stabilizing PD DARE solutions when `H > 0`)**: Under `G ≥ 0` and
`H > 0`, every positive definite solution `X` of `dareOp A G H X = X` has discrete-time
asymptotically stable closed-loop matrix `closedLoop A G X` and is stabilizing. -/
theorem posDef_dareSol_isDiscreteAsympStable_of_posDef {A G H X : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosDef) (hX : X.PosDef) (hsol : dareOp A G H X = X) :
    isDiscreteAsympStable (closedLoop A G X) ∧ isStabilizing A G H X := by
  have hasymp : isDiscreteAsympStable (closedLoop A G X) := by
    refine steinOp_posDef_iff_isDiscreteAsympStable.mp ⟨X, hX, ?_⟩
    rw [steinOp_closedLoop_of_dareSol hG hX.posSemidef hsol]
    exact hH.add_posSemidef (hG.conjTranspose_mul_mul_same (X * closedLoop A G X))
  exact ⟨hasymp, isStabilizing_iff.mpr
    ⟨hX.isHermitian, one_add_mul_posSemidef_isUnit hG hX.posSemidef, hsol, hasymp⟩⟩

end DareStability

end Papers.arxiv_2110_11706
