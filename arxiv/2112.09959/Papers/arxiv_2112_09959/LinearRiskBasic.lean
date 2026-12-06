module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.StandardRiskStability
public import Papers.arxiv_2112_09959.SupportFunctionBlocks

import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Linear Portfolio Loss Objectives, Worst-Case Moments, and Directional Bures Bounds

Core definitions and directional Bures–Gelbrich matrix inequalities supporting Section 4.2
(Theorem 5, Corollary 4 repaired, Proposition 6) of Nguyen, Shafiee, Filipović, and Kuhn,
*"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`), proved under standard Lean
axioms.

## Main declarations

- `portfolioLinearGelbrichObj`: regularized mean–standard-deviation portfolio objective.
- `worstCaseMean`, `worstCaseCov`: extremal mean and covariance formulas (`prop:WC`).
- `equalWeightPortfolio`: equally weighted portfolio `(1 / n) e` (`corol:1/N`).
- `directional_bures_upper_and_eq`: directional Bures upper bound and equality characterization.
- `gelbrichDistSq_worstCase`, `linear_gelbrich_moment_upper`: attainment and upper-bound lemmas.

## Source correspondence

- `theorem:meanstd`, `corol:1/N`, `prop:WC` (`arxiv.tex:640–686, 1879–2011`).

## Formalization Notes

None in this helper module; Corollary 4 boundary conditions are documented in
`LinearRiskReduction.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section LinearGelbrichDefsAndBounds

variable {n : ℕ}

/-- Regularized mean–standard-deviation portfolio objective appearing in Theorem 5 and
Corollary 4 (`eq:optimize-w-gelbrich`). -/
@[expose]
def portfolioLinearGelbrichObj (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (α ρ : ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪μHat, w⟫ + α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ + ρ * Real.sqrt (1 + α ^ 2) * ‖w‖

/-- Definitional expansion of `portfolioLinearGelbrichObj`. -/
lemma portfolioLinearGelbrichObj_def (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (α ρ : ℝ) :
    portfolioLinearGelbrichObj μHat SHat α ρ =
      fun w ↦ -⟪μHat, w⟫ + α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + α ^ 2) * ‖w‖ :=
  rfl

/-- Pointwise evaluation of `portfolioLinearGelbrichObj`. -/
@[simp, grind =]
lemma portfolioLinearGelbrichObj_apply (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (α ρ : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    portfolioLinearGelbrichObj μHat SHat α ρ w =
      -⟪μHat, w⟫ + α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + α ^ 2) * ‖w‖ :=
  rfl

/-- Worst-case mean `μ*` from Proposition 6 (`prop:WC`). -/
@[expose]
def worstCaseMean (μHat : EuclideanSpace ℝ (Fin n)) (α ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  μHat - (ρ / (Real.sqrt (1 + α ^ 2) * ‖w‖)) • w

/-- Definitional expansion of `worstCaseMean`. -/
lemma worstCaseMean_def (μHat : EuclideanSpace ℝ (Fin n)) (α ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    worstCaseMean μHat α ρ w = μHat - (ρ / (Real.sqrt (1 + α ^ 2) * ‖w‖)) • w :=
  rfl

/-- Pointwise coordinate evaluation of `worstCaseMean`. -/
@[simp, grind =]
lemma worstCaseMean_apply (μHat : EuclideanSpace ℝ (Fin n)) (α ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    worstCaseMean μHat α ρ w i =
      μHat i - (ρ / (Real.sqrt (1 + α ^ 2) * ‖w‖)) * w i :=
  rfl

/-- Worst-case covariance `S*` from Proposition 6 (`prop:WC`). -/
@[expose]
def worstCaseCov (SHat : Matrix (Fin n) (Fin n) ℝ) (α ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let c : ℝ := ρ * α / (Real.sqrt (1 + α ^ 2) * ‖w‖ * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫)
  let Rmat : Matrix (Fin n) (Fin n) ℝ := 1 + c • Matrix.vecMulVec w.ofLp w.ofLp
  Rmat * SHat * Rmat

/-- Definitional expansion of `worstCaseCov`. -/
lemma worstCaseCov_def (SHat : Matrix (Fin n) (Fin n) ℝ) (α ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    worstCaseCov SHat α ρ w =
      let c : ℝ := ρ * α / (Real.sqrt (1 + α ^ 2) * ‖w‖ * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫)
      (1 + c • Matrix.vecMulVec w.ofLp w.ofLp) * SHat *
        (1 + c • Matrix.vecMulVec w.ofLp w.ofLp) :=
  rfl

/-- Equally weighted portfolio `(1 / n) e ∈ ℝ^n` from Corollary 4 (`corol:1/N`). -/
@[expose]
def equalWeightPortfolio (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ) / n)

/-- Coordinate evaluation of `equalWeightPortfolio`. -/
@[simp, grind =]
lemma equalWeightPortfolio_apply (i : Fin n) :
    (equalWeightPortfolio n) i = (1 : ℝ) / n :=
  rfl

/-- Directional Bures lower bound (with equality characterization): for any `S₀, SHat ∈ S_+^n`
and unit vector `u` (`‖u‖ = 1`),
`√⟪u, S₀ u⟫ - √⟪u, SHat u⟫ ≤ √(Tr(S₀) + Tr(SHat) - 2 Tr((S₀^(1/2) SHat S₀^(1/2))^(1/2)))`,
and if equality holds with `SHat ≻ 0`, then `S₀` is uniquely determined as
`(1 + c u uᵀ) SHat (1 + c u uᵀ)`. -/
lemma directional_bures_upper_and_eq {S₀ SHat : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosSemidef) (hSHat : SHat.PosSemidef)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    let buresSq := S₀.trace + SHat.trace -
      2 * (CFC.sqrt (CFC.sqrt S₀ * SHat * CFC.sqrt S₀)).trace
    Real.sqrt ⟪u, S₀.toEuclideanLin u⟫ - Real.sqrt ⟪u, SHat.toEuclideanLin u⟫ ≤
      Real.sqrt buresSq ∧
      (SHat.PosDef → 0 < Real.sqrt buresSq →
        Real.sqrt ⟪u, S₀.toEuclideanLin u⟫ - Real.sqrt ⟪u, SHat.toEuclideanLin u⟫ =
          Real.sqrt buresSq →
        S₀ = (1 + (Real.sqrt buresSq / Real.sqrt ⟪u, SHat.toEuclideanLin u⟫) •
            Matrix.vecMulVec u.ofLp u.ofLp) * SHat *
          (1 + (Real.sqrt buresSq / Real.sqrt ⟪u, SHat.toEuclideanLin u⟫) •
            Matrix.vecMulVec u.ofLp u.ofLp)) := by
  intro buresSq
  obtain ⟨C, hblk, hCtr⟩ := exists_posSemidef_fromBlocks_gelbrichDistSq hS₀ hSHat
  obtain ⟨P, hPop, hCeq⟩ := MeasureTheory.exists_contraction_sqrt_of_posSemidef_fromBlocks hblk
  set L := CFC.sqrt S₀
  set M := CFC.sqrt SHat
  have hL_psd : L.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₀)
  have hM_psd : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg SHat)
  have hLt : Lᵀ = L := hL_psd.isHermitian.eq
  have hMt : Mᵀ = M := hM_psd.isHermitian.eq
  have hLL : L * L = S₀ := CFC.sqrt_mul_sqrt_self S₀ hS₀.nonneg
  have hMM : M * M = SHat := CFC.sqrt_mul_sqrt_self SHat hSHat.nonneg
  have hP_quad : ∀ v : EuclideanSpace ℝ (Fin n), ‖P.toEuclideanLin v‖ ≤ ‖v‖ := fun v ↦ by
    open scoped Matrix.Norms.L2Operator in
    calc ‖P.toEuclideanLin v‖
        ≤ ‖P.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ :=
          P.toEuclideanLin.toContinuousLinearMap.le_opNorm v
      _ = ‖P‖ * ‖v‖ := by simp only [Matrix.l2_opNorm_def]; rfl
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hPop (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have hsub_P_psd : (1 - Pᵀ * P).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; ext i j
      simp [Matrix.one_apply, Matrix.mul_apply, mul_comm, eq_comm]
    · let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
      have hv := hP_quad v
      have hsq : ‖P.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        nlinarith [norm_nonneg (P.toEuclideanLin v)]
      have hnorm_v : ‖v‖ ^ 2 = x ⬝ᵥ x := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v, Real.norm_eq_abs, dotProduct, sq]
      have hnorm_Pv : ‖P.toEuclideanLin v‖ ^ 2 = x ⬝ᵥ (Pᵀ * P) *ᵥ x := by
        rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, ← LinearMap.comp_apply,
          ← Matrix.toLpLin_mul_same]
        simp [v, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
      have hdiff : x ⬝ᵥ (1 - Pᵀ * P) *ᵥ x = x ⬝ᵥ x - x ⬝ᵥ (Pᵀ * P) *ᵥ x := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      simp only [star_trivial]; linarith
  have hM_sub_psd : (M * (1 - Pᵀ * P) * Mᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hsub_P_psd.mul_mul_conjTranspose_same M
  have hMP_t : (M * Pᵀ) * (M * Pᵀ)ᵀ = M * (Pᵀ * P) * M := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hMt, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have hM_diff_eq : M * (1 - Pᵀ * P) * Mᵀ = M * Mᵀ - (M * Pᵀ) * (M * Pᵀ)ᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hMP_t, hMt]
  let B : Matrix (Fin n) (Fin n) ℝ := L - P * M
  have htr_bures_decomp : buresSq =
      (B * Bᵀ).trace + (M * (1 - Pᵀ * P) * Mᵀ).trace := by
    dsimp only [buresSq, B]
    rw [← hCtr, hM_diff_eq, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    have hMPt_tr : (M * Pᵀ * (M * Pᵀ)ᵀ).trace = (P * M * (P * M)ᵀ).trace := by
      have h1 : P * M * (P * M)ᵀ = ((M * Pᵀ)ᵀ) * (M * Pᵀ) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hMt]
      rw [h1, Matrix.trace_mul_comm ((M * Pᵀ)ᵀ) (M * Pᵀ), ← Matrix.trace_transpose,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    have hsym1 : (P * M * Lᵀ).trace = C.trace := by
      calc (P * M * Lᵀ).trace = (Lᵀ * (P * M)).trace := Matrix.trace_mul_comm _ _
        _ = (L * P * M).trace := by rw [hLt, Matrix.mul_assoc]
        _ = C.trace := by rw [hCeq]
    have hsym2 : (L * (P * M)ᵀ).trace = C.trace := by
      calc (L * (P * M)ᵀ).trace = ((P * M)ᵀ * L).trace := Matrix.trace_mul_comm _ _
        _ = (Lᵀ * (P * M)).trace := by
              rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (L * P * M).trace := by rw [hLt, Matrix.mul_assoc]
        _ = C.trace := by rw [hCeq]
    have hLL_tr : (L * Lᵀ).trace = S₀.trace := by rw [hLt, hLL]
    have hMM_tr : (M * Mᵀ).trace = SHat.trace := by rw [hMt, hMM]
    linarith
  let Qperp : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec u.ofLp u.ofLp
  have hQperp_psd : Qperp.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; ext i j
      simp [Qperp, Matrix.one_apply, Matrix.vecMulVec_apply, mul_comm, eq_comm]
    · let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
      have hcs : |⟪u, v⟫| ≤ ‖v‖ := by simpa [hu] using abs_real_inner_le_norm u v
      have hsq : ⟪u, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ⟪u, v⟫, norm_nonneg v]
      have h1 : x ⬝ᵥ Qperp *ᵥ x = ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
        dsimp only [Qperp]; rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        have hv1 : x ⬝ᵥ x = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [v, Real.norm_eq_abs, dotProduct, sq]
        have hv2 : x ⬝ᵥ (Matrix.vecMulVec u.ofLp u.ofLp *ᵥ x) = ⟪u, v⟫ ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, PiLp.inner_apply,
            RCLike.inner_apply, conj_trivial, v, sq]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hv1, hv2]
      simp only [star_trivial]; linarith
  have hBQ_psd : (B * Qperp * Bᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQperp_psd.mul_mul_conjTranspose_same B
  have hBB_decomp : (B * Bᵀ).trace = ‖B.toEuclideanLin u‖ ^ 2 + (B * Qperp * Bᵀ).trace := by
    have hdiff : B * Qperp * Bᵀ = B * Bᵀ - B * Matrix.vecMulVec u.ofLp u.ofLp * Bᵀ := by
      dsimp only [Qperp]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    have htr_u : (B * Matrix.vecMulVec u.ofLp u.ofLp * Bᵀ).trace = ‖B.toEuclideanLin u‖ ^ 2 := by
      have h1 : (B * Matrix.vecMulVec u.ofLp u.ofLp * Bᵀ).trace =
          (Bᵀ * B * Matrix.vecMulVec u.ofLp u.ofLp).trace := by
        calc (B * Matrix.vecMulVec u.ofLp u.ofLp * Bᵀ).trace
            = (Bᵀ * (B * Matrix.vecMulVec u.ofLp u.ofLp)).trace := Matrix.trace_mul_comm _ _
          _ = (Bᵀ * B * Matrix.vecMulVec u.ofLp u.ofLp).trace := by rw [Matrix.mul_assoc]
      have h2 : (Bᵀ * B * Matrix.vecMulVec u.ofLp u.ofLp).trace =
          ⟪u, (Bᵀ * B).toEuclideanLin u⟫ := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsym : ∑ x, Bᵀ i x * B x k = ∑ x, Bᵀ k x * B x i := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [Matrix.transpose_apply, mul_comm]
        rw [hsym]; ring
      rw [h1, h2, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        ← Matrix.conjTranspose_eq_transpose_of_trivial B,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    rw [hdiff, Matrix.trace_sub, htr_u]; ring
  have hLu : ‖L.toEuclideanLin u‖ = Real.sqrt ⟪u, S₀.toEuclideanLin u⟫ := by
    have hsq : ‖L.toEuclideanLin u‖ ^ 2 = ⟪u, S₀.toEuclideanLin u⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hLt, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, hLL]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hMu : ‖M.toEuclideanLin u‖ = Real.sqrt ⟪u, SHat.toEuclideanLin u⟫ := by
    have hsq : ‖M.toEuclideanLin u‖ ^ 2 = ⟪u, SHat.toEuclideanLin u⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hMt, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, hMM]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hB_u : B.toEuclideanLin u = L.toEuclideanLin u - P.toEuclideanLin (M.toEuclideanLin u) := by
    dsimp only [B]
    rw [map_sub, Matrix.toLpLin_mul_same, LinearMap.sub_apply, LinearMap.comp_apply]
  have hPMu : ‖P.toEuclideanLin (M.toEuclideanLin u)‖ ≤ ‖M.toEuclideanLin u‖ :=
    hP_quad (M.toEuclideanLin u)
  have htri : ‖L.toEuclideanLin u‖ - ‖P.toEuclideanLin (M.toEuclideanLin u)‖ ≤
      ‖B.toEuclideanLin u‖ := by
    rw [hB_u]; exact norm_sub_norm_le _ _
  have hBu_le_bures : ‖B.toEuclideanLin u‖ ≤ Real.sqrt buresSq := by
    have hsq_le : ‖B.toEuclideanLin u‖ ^ 2 ≤ buresSq := by
      rw [htr_bures_decomp, hBB_decomp]
      linarith [hBQ_psd.trace_nonneg, hM_sub_psd.trace_nonneg]
    exact Real.le_sqrt_of_sq_le hsq_le
  refine ⟨by rw [← hLu, ← hMu]; linarith, fun hSHat_pd _ heq ↦ ?_⟩
  rw [← hLu, ← hMu] at heq
  have hBu_eq : ‖B.toEuclideanLin u‖ = Real.sqrt buresSq := by linarith
  have hPMu_eq : ‖P.toEuclideanLin (M.toEuclideanLin u)‖ = ‖M.toEuclideanLin u‖ := by linarith
  have hBQ_tr0 : (B * Qperp * Bᵀ).trace = 0 := by
    have hBu_sq : ‖B.toEuclideanLin u‖ ^ 2 = buresSq := by
      rw [hBu_eq, Real.sq_sqrt (by linarith [sq_nonneg ‖B.toEuclideanLin u‖,
        htr_bures_decomp, hBB_decomp, hBQ_psd.trace_nonneg, hM_sub_psd.trace_nonneg])]
    linarith [htr_bures_decomp, hBB_decomp, hBQ_psd.trace_nonneg, hM_sub_psd.trace_nonneg]
  have hMsub_tr0 : (M * (1 - Pᵀ * P) * Mᵀ).trace = 0 := by
    have hBu_sq : ‖B.toEuclideanLin u‖ ^ 2 = buresSq := by
      rw [hBu_eq, Real.sq_sqrt (by linarith [sq_nonneg ‖B.toEuclideanLin u‖,
        htr_bures_decomp, hBB_decomp, hBQ_psd.trace_nonneg, hM_sub_psd.trace_nonneg])]
    linarith [htr_bures_decomp, hBB_decomp, hBQ_psd.trace_nonneg, hM_sub_psd.trace_nonneg]
  have hQperp_sq : Qperp * Qperp = Qperp := by
    dsimp only [Qperp]
    have huu : Matrix.vecMulVec u.ofLp u.ofLp * Matrix.vecMulVec u.ofLp u.ofLp =
        Matrix.vecMulVec u.ofLp u.ofLp := by
      ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      have h1 : ∑ k, u.ofLp k ^ 2 = 1 := by
        have := congrArg (· ^ 2) hu; rw [one_pow, EuclideanSpace.norm_sq_eq] at this
        simpa only [Real.norm_eq_abs, sq_abs] using this
      calc ∑ k, u.ofLp i * u.ofLp k * (u.ofLp k * u.ofLp j)
          = (∑ k, u.ofLp k ^ 2) * (u.ofLp i * u.ofLp j) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = u.ofLp i * u.ofLp j := by rw [h1, one_mul]
    noncomm_ring [huu]
  have hQperp_t : Qperpᵀ = Qperp := hQperp_psd.isHermitian.eq
  have hBQ_zero : B * Qperp = 0 := by
    have hprod : (B * Qperp) * (B * Qperp)ᵀ = B * Qperp * Bᵀ := by
      rw [Matrix.transpose_mul, hQperp_t, Matrix.mul_assoc B Qperp, ← Matrix.mul_assoc Qperp Qperp,
        hQperp_sq, Matrix.mul_assoc]
    have hsum0 : ∑ i, ∑ j, (B * Qperp) i j ^ 2 = 0 := by
      rw [← hBQ_tr0, ← hprod]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sq]
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      Finset.sum_nonneg fun s _ ↦ sq_nonneg ((B * Qperp) r s)).mp hsum0 i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  have hM_pd : M.PosDef := by
    have hSHat_det : IsUnit SHat.det := (Matrix.isUnit_iff_isUnit_det SHat).mp hSHat_pd.isUnit
    have hMdet : IsUnit M.det := by
      rw [← hMM, Matrix.det_mul] at hSHat_det
      exact isUnit_of_mul_isUnit_left hSHat_det
    exact hM_psd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr hMdet)
  have hPT_orth : Pᵀ * P = 1 := by
    set Rsub := CFC.sqrt (1 - Pᵀ * P)
    have hRsub_psd : Rsub.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hRsub_t : Rsubᵀ = Rsub := hRsub_psd.isHermitian.eq
    have hRR : Rsub * Rsub = 1 - Pᵀ * P := CFC.sqrt_mul_sqrt_self _ hsub_P_psd.nonneg
    have hprod : (M * Rsub) * (M * Rsub)ᵀ = M * (1 - Pᵀ * P) * Mᵀ := by
      rw [Matrix.transpose_mul, hRsub_t, Matrix.mul_assoc M Rsub, ← Matrix.mul_assoc Rsub Rsub,
        hRR, Matrix.mul_assoc]
    have hsum0 : ∑ i, ∑ j, (M * Rsub) i j ^ 2 = 0 := by
      rw [← hMsub_tr0, ← hprod]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sq]
    have hMR0 : M * Rsub = 0 := by
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        Finset.sum_nonneg fun s _ ↦ sq_nonneg ((M * Rsub) r s)).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j))
    have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit
    have hR0 : Rsub = 0 := by
      calc Rsub = (M⁻¹ * M) * Rsub := by rw [Matrix.nonsing_inv_mul M hMdet, Matrix.one_mul]
        _ = M⁻¹ * (M * Rsub) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hMR0, Matrix.mul_zero]
    have h1 : 1 - Pᵀ * P = 0 := by rw [← hRR, hR0, Matrix.mul_zero]
    exact (sub_eq_zero.mp h1).symm
  have _ : NeZero n := ⟨fun hn0 ↦ by
    subst hn0
    have hu0 : u = 0 := Subsingleton.elim u 0
    rw [hu0, norm_zero] at hu; norm_num at hu⟩
  have hMu_pos : 0 < ‖M.toEuclideanLin u‖ := by
    rw [hMu, Real.sqrt_pos]
    have hmin := Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner hSHat_pd.isHermitian u
    rw [hu, one_pow, mul_one, RCLike.re_to_real] at hmin
    exact lt_of_lt_of_le (Matrix.PosDef.minEigenvalue_pos hSHat_pd) hmin
  set y := P.toEuclideanLin (M.toEuclideanLin u)
  set x := L.toEuclideanLin u
  have hy_pos : 0 < ‖y‖ := by rw [hPMu_eq]; exact hMu_pos
  have hx_eq_norm : ‖x‖ = ‖y‖ + ‖x - y‖ := by
    have : ‖x - y‖ = Real.sqrt buresSq := by rw [← hB_u]; exact hBu_eq
    linarith [hPMu_eq]
  have hcollinear : x - y = (Real.sqrt buresSq / ‖M.toEuclideanLin u‖) • y := by
    set d := x - y
    have hd_norm : ‖d‖ = Real.sqrt buresSq := by
      calc ‖d‖ = ‖B.toEuclideanLin u‖ := by rw [hB_u]
        _ = Real.sqrt buresSq := hBu_eq
    have hx_sum : y + d = x := add_sub_cancel y x
    have hnorm_sq : ‖y + d‖ ^ 2 = (‖y‖ + ‖d‖) ^ 2 := by rw [hx_sum, hx_eq_norm]
    rw [norm_add_sq_real] at hnorm_sq
    have hinner_eq : ⟪y, d⟫ = ‖y‖ * ‖d‖ := by linarith
    have hinner_dy : ⟪d, y⟫ = ‖y‖ * ‖d‖ := by rw [real_inner_comm, hinner_eq]
    have hdiff_sq : ‖d - (‖d‖ / ‖y‖) • y‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, inner_smul_right, hinner_dy, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg d) hy_pos.le), mul_pow]
      have := hy_pos.ne'; field_simp; ring
    have hd_eq : d = (‖d‖ / ‖y‖) • y :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    rw [hd_eq, hd_norm, hPMu_eq]
  set c := Real.sqrt buresSq / Real.sqrt ⟪u, SHat.toEuclideanLin u⟫
  have hBu_vec : B.toEuclideanLin u = c • (P * M).toEuclideanLin u := by
    rw [hB_u, show L.toEuclideanLin u - P.toEuclideanLin (M.toEuclideanLin u) = x - y from rfl,
      hcollinear, hMu, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hBu_mat : B * Matrix.vecMulVec u.ofLp u.ofLp =
      c • (P * M * Matrix.vecMulVec u.ofLp u.ofLp) := by
    ext i j
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hBu_vec
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at hi
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ k, B i k * (u.ofLp k * u.ofLp j)
        = (∑ k, B i k * u.ofLp k) * u.ofLp j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
      _ = (c * ∑ k, (P * M) i k * u.ofLp k) * u.ofLp j := by rw [hi]
      _ = c * ∑ k, (P * M) i k * (u.ofLp k * u.ofLp j) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hB_eq : B = c • (P * M * Matrix.vecMulVec u.ofLp u.ofLp) := by
    calc B = B * (1 : Matrix (Fin n) (Fin n) ℝ) := (Matrix.mul_one B).symm
      _ = B * (Matrix.vecMulVec u.ofLp u.ofLp + Qperp) := by
            congr 1; dsimp only [Qperp]; exact (add_sub_cancel _ _).symm
      _ = B * Matrix.vecMulVec u.ofLp u.ofLp + B * Qperp := Matrix.mul_add _ _ _
      _ = c • (P * M * Matrix.vecMulVec u.ofLp u.ofLp) := by rw [hBQ_zero, add_zero, hBu_mat]
  set Rmat : Matrix (Fin n) (Fin n) ℝ := 1 + c • Matrix.vecMulVec u.ofLp u.ofLp
  have hRmat_t : Rmatᵀ = Rmat := by
    dsimp only [Rmat]; rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
    congr 2; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  have hL_eq : L = P * M * Rmat := by
    calc L = P * M + B := by dsimp only [B]; exact (add_sub_cancel _ _).symm
      _ = P * M + c • (P * M * Matrix.vecMulVec u.ofLp u.ofLp) := by rw [hB_eq]
      _ = P * M * Rmat := by
            dsimp only [Rmat]; rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  calc S₀ = Lᵀ * L := by rw [hLt, hLL]
    _ = ((P * M * Rmat)ᵀ) * (P * M * Rmat) := by rw [hL_eq]
    _ = (Rmatᵀ * (Mᵀ * Pᵀ)) * (P * M * Rmat) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul]
    _ = Rmat * (M * (Pᵀ * P) * M) * Rmat := by
          rw [hRmat_t, hMt]; noncomm_ring
    _ = Rmat * SHat * Rmat := by rw [hPT_orth, Matrix.mul_one, hMM]

lemma gelbrichDistSq_worstCase (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    let μStar := worstCaseMean μHat α ρ w
    let SStar := worstCaseCov SHat α ρ w
    (0 < ⟪w, SHat.toEuclideanLin w⟫ →
      SStar.PosSemidef ∧
        gelbrichDistSq μStar μHat SStar SHat = ρ ^ 2 ∧
        ⟪w, SStar.toEuclideanLin w⟫ =
          (Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
            ρ * α / Real.sqrt (1 + α ^ 2) * ‖w‖) ^ 2) := by
  intro μStar SStar hwS
  let c : ℝ := ρ * α / (Real.sqrt (1 + α ^ 2) * ‖w‖ * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hs_pos : 0 < Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ := Real.sqrt_pos.mpr hwS
  have h1a : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  let Rmat : Matrix (Fin n) (Fin n) ℝ := 1 + c • Matrix.vecMulVec w.ofLp w.ofLp
  have hR_psd : Rmat.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; ext i j
      simp [Rmat, Matrix.one_apply, Matrix.vecMulVec_apply, mul_comm, eq_comm]
    · simp only [star_trivial, Rmat, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hx_vmv : x ⬝ᵥ Matrix.vecMulVec w.ofLp w.ofLp *ᵥ x = (∑ i, w.ofLp i * x i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hx_vmv]
      exact add_nonneg (dotProduct_self_star_nonneg x) (mul_nonneg hc_nn (sq_nonneg _))
  have hSStar_eq : SStar = Rmat * SHat * Rmat := rfl
  have hSStar_psd : SStar.PosSemidef := by
    rw [hSStar_eq, show Rmat * SHat * Rmat = Rmat * SHat * Rmatᴴ by rw [hR_psd.isHermitian.eq]]
    exact hSHat.mul_mul_conjTranspose_same Rmat
  have hmu_sq : ‖μStar - μHat‖ ^ 2 = ρ ^ 2 / (1 + α ^ 2) := by
    dsimp [μStar, worstCaseMean]
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hρ (mul_nonneg h1a.le hw_pos.le)), mul_pow, div_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    have hw_ne : ‖w‖ ≠ 0 := hw_pos.ne'
    have h1a_ne : (1 : ℝ) + α ^ 2 ≠ 0 := by positivity
    field_simp
  have hdiff_R : (1 - Rmat) ^ 2 = (c ^ 2 * ‖w‖ ^ 2) • Matrix.vecMulVec w.ofLp w.ofLp := by
    have h1R : 1 - Rmat = -(c • Matrix.vecMulVec w.ofLp w.ofLp) := by dsimp [Rmat]; abel
    have hww : Matrix.vecMulVec w.ofLp w.ofLp * Matrix.vecMulVec w.ofLp w.ofLp =
        ‖w‖ ^ 2 • Matrix.vecMulVec w.ofLp w.ofLp := by
      ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      have hw2 : ∑ k, w.ofLp k ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
      calc ∑ k, w.ofLp i * w.ofLp k * (w.ofLp k * w.ofLp j)
          = (∑ k, w.ofLp k ^ 2) * (w.ofLp i * w.ofLp j) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ‖w‖ ^ 2 * (w.ofLp i * w.ofLp j) := by rw [hw2]
    rw [h1R, sq, neg_mul_neg, Matrix.smul_mul, Matrix.mul_smul, hww, smul_smul, smul_smul]
    congr 1; ring
  have htr_SW : (SHat * Matrix.vecMulVec w.ofLp w.ofLp).trace = ⟪w, SHat.toEuclideanLin w⟫ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsym := congrFun (congrFun hSHat.isHermitian.eq k)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hki : SHat i k = SHat k i := by simpa [Matrix.transpose_apply] using hsym i
      rw [hki]; ring
  have hgb_eq : gelbrichDistSq μStar μHat SStar SHat = ρ ^ 2 := by
    rw [hSStar_eq, gelbrichDistSq_conj_posSemidef μStar μHat hSHat hR_psd, hmu_sq, hdiff_R,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr_SW]
    dsimp [c]
    have h1a_sq : Real.sqrt (1 + α ^ 2) ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
    have hs_sq : Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ ^ 2 = ⟪w, SHat.toEuclideanLin w⟫ :=
      Real.sq_sqrt hwS.le
    have hw_ne : ‖w‖ ≠ 0 := hw_pos.ne'
    have hs_ne : Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ ≠ 0 := hs_pos.ne'
    have h1a_ne : Real.sqrt (1 + α ^ 2) ≠ 0 := h1a.ne'
    have h1a_ne' : (1 : ℝ) + α ^ 2 ≠ 0 := by positivity
    rw [div_pow, mul_pow, mul_pow, mul_pow, h1a_sq, hs_sq]; field_simp
  have hRw_eq : Rmat.toEuclideanLin w = (1 + c * ‖w‖ ^ 2) • w := by
    ext i
    simp only [Rmat, Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
    have hw2 : ∑ k, w.ofLp k * w.ofLp k = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [← sq, Real.norm_eq_abs, sq_abs]
    calc w.ofLp i + c * ∑ k, w.ofLp i * w.ofLp k * w.ofLp k
        = w.ofLp i + c * (w.ofLp i * ∑ k, w.ofLp k * w.ofLp k) := by
            congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (1 + c * ‖w‖ ^ 2) * w.ofLp i := by rw [hw2]; ring
  have hwSStar_eq : ⟪w, SStar.toEuclideanLin w⟫ =
      (Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ + ρ * α / Real.sqrt (1 + α ^ 2) * ‖w‖) ^ 2 := by
    have hRt : Rmatᵀ = Rmat := hR_psd.isHermitian.eq
    calc ⟪w, (Rmat * SHat * Rmat).toEuclideanLin w⟫
        = ⟪Rmat.toEuclideanLin w, SHat.toEuclideanLin (Rmat.toEuclideanLin w)⟫ := by
            rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
              LinearMap.comp_apply, ← LinearMap.adjoint_inner_left,
              ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_eq_transpose_of_trivial, hRt]
      _ = (1 + c * ‖w‖ ^ 2) ^ 2 * ⟪w, SHat.toEuclideanLin w⟫ := by
            rw [hRw_eq, inner_smul_left, map_smul, inner_smul_right, conj_trivial]; ring
      _ = (Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ + ρ * α / Real.sqrt (1 + α ^ 2) * ‖w‖) ^ 2 := by
            have hs_sq : Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ ^ 2 = ⟪w, SHat.toEuclideanLin w⟫ :=
              Real.sq_sqrt hwS.le
            dsimp [c]
            have hw_ne : ‖w‖ ≠ 0 := hw_pos.ne'
            have hs_ne : Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ ≠ 0 := hs_pos.ne'
            have h1a_ne : Real.sqrt (1 + α ^ 2) ≠ 0 := h1a.ne'
            calc (1 + ρ * α / (Real.sqrt (1 + α ^ 2) * ‖w‖ *
                    Real.sqrt ⟪w, SHat.toEuclideanLin w⟫) * ‖w‖ ^ 2) ^ 2 *
                  ⟪w, SHat.toEuclideanLin w⟫
                = (1 + ρ * α / (Real.sqrt (1 + α ^ 2) *
                    Real.sqrt ⟪w, SHat.toEuclideanLin w⟫) * ‖w‖) ^ 2 *
                    Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ ^ 2 := by
                    rw [hs_sq]; congr 2; field_simp
              _ = ((1 + ρ * α / (Real.sqrt (1 + α ^ 2) *
                    Real.sqrt ⟪w, SHat.toEuclideanLin w⟫) * ‖w‖) *
                    Real.sqrt ⟪w, SHat.toEuclideanLin w⟫) ^ 2 := (mul_pow _ _ _).symm
              _ = (Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
                    ρ * α / Real.sqrt (1 + α ^ 2) * ‖w‖) ^ 2 := by congr 1; field_simp
  exact ⟨hSStar_psd, hgb_eq, hwSStar_eq⟩

lemma linear_gelbrich_moment_upper {μ μHat : EuclideanSpace ℝ (Fin n)}
    {S₀ SHat : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) (hSHat : SHat.PosSemidef)
    {α ρ : ℝ} (hα : 0 ≤ α) (hgb : gelbrichDist μ μHat S₀ SHat ≤ ρ)
    (w : EuclideanSpace ℝ (Fin n)) :
    -⟪μ, w⟫ + α * Real.sqrt ⟪w, S₀.toEuclideanLin w⟫ ≤
      -⟪μHat, w⟫ + α * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ + ρ * Real.sqrt (1 + α ^ 2) * ‖w‖ := by
  by_cases hw : w = 0
  · subst hw; simp [inner_zero_right]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u : EuclideanSpace ℝ (Fin n) := (1 / ‖w‖) • w
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, one_div, abs_inv, abs_of_nonneg hw_pos.le]
      exact inv_mul_cancel₀ hw_pos.ne'
    have hw_eq : w = ‖w‖ • u := by
      ext i; simp only [u, PiLp.smul_apply, smul_eq_mul]
      have := hw_pos.ne'; field_simp
    have hdir := (directional_bures_upper_and_eq hS₀ hSHat hu).1
    have hμ_bound : ⟪μHat - μ, w⟫ ≤ ‖μ - μHat‖ * ‖w‖ := by
      rw [norm_sub_rev]; exact real_inner_le_norm (μHat - μ) w
    have hS₀_u : Real.sqrt ⟪w, S₀.toEuclideanLin w⟫ =
        ‖w‖ * Real.sqrt ⟪u, S₀.toEuclideanLin u⟫ := by
      conv_lhs => rw [hw_eq]
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw_pos.le]
    have hSHat_u : Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ =
        ‖w‖ * Real.sqrt ⟪u, SHat.toEuclideanLin u⟫ := by
      conv_lhs => rw [hw_eq]
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw_pos.le]
    set buresSq := S₀.trace + SHat.trace -
      2 * (CFC.sqrt (CFC.sqrt S₀ * SHat * CFC.sqrt S₀)).trace
    have hgb_sq : ‖μ - μHat‖ ^ 2 + buresSq ≤ ρ ^ 2 := by
      have h0 : 0 ≤ gelbrichDist μ μHat S₀ SHat := gelbrichDist_nonneg μ μHat S₀ SHat
      have hsq : gelbrichDistSq μ μHat S₀ SHat ≤ ρ ^ 2 := by
        rw [← gelbrichDist_sq hS₀ hSHat]; nlinarith
      rw [gelbrichDistSq_def] at hsq
      dsimp only [buresSq]; linarith
    have hbures_nn : 0 ≤ buresSq := by
      have h := gelbrichDistSq_nonneg hS₀ hSHat (μ₁ := 0) (μ₂ := 0)
      simpa only [gelbrichDistSq_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add] using h
    have hcs_2d : ‖μ - μHat‖ + α * Real.sqrt buresSq ≤ Real.sqrt (1 + α ^ 2) * ρ := by
      have hsq_diff : 0 ≤ (α * ‖μ - μHat‖ - Real.sqrt buresSq) ^ 2 := sq_nonneg _
      have hbures_sq : Real.sqrt buresSq ^ 2 = buresSq := Real.sq_sqrt hbures_nn
      have hprod_sq : (‖μ - μHat‖ + α * Real.sqrt buresSq) ^ 2 ≤ (1 + α ^ 2) * ρ ^ 2 := by
        nlinarith
      have hρ_nn : 0 ≤ ρ := (gelbrichDist_nonneg μ μHat S₀ SHat).trans hgb
      exact le_of_sq_le_sq (by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hprod_sq) (by positivity)
    have h1 : -⟪μ, w⟫ + ⟪μHat, w⟫ = ⟪μHat - μ, w⟫ := by rw [inner_sub_left]; ring
    nlinarith [mul_le_mul_of_nonneg_right hcs_2d hw_pos.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdir hα) hw_pos.le]

end LinearGelbrichDefsAndBounds

end Papers.arxiv_2112_09959

end
