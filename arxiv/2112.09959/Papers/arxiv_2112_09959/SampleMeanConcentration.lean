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

public import Papers.arxiv_2112_09959.SubGaussianFiniteSample

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Empirical Estimators and Sample-Mean Concentration (`lemma:sample-mean`)

Formalization of empirical mean / covariance estimators and the repaired sample-mean concentration
inequality (Lemma 5, `lemma:sample-mean`, Appendix B) of Nguyen, Shafiee, Filipović, and Kuhn,
*"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`), proved under standard Lean
axioms:

- `sampleMeanVec`, `sampleSecondMomentMat`, `sampleCovMat`, `posSemidef_sampleCovMat`.
- `sample_mean_concentration_explicit`, `sample_mean_concentration`: Hsu–Kakutani–Zhang tail
  bound with `C ≤ √(σ² / λ_min(S))` repairing `C ≤ σ / √‖S‖` in `arxiv.tex:1703, 1713`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib Matrix Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section SampleMeanConcentration

open scoped Matrix.Norms.L2Operator NNReal

variable {n N : ℕ}

/-- **Sample mean estimator** `(1 / N) • ∑ k : Fin N, ω k` (`corollary:finite-sample:SAA`). -/
@[expose]
def sampleMeanVec (N : ℕ) (ω : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (N : ℝ)⁻¹ • ∑ k : Fin N, ω k

/-- Definitional expansion of `sampleMeanVec`. -/
lemma sampleMeanVec_def (N : ℕ) (ω : Fin N → EuclideanSpace ℝ (Fin n)) :
    sampleMeanVec N ω = (N : ℝ)⁻¹ • ∑ k : Fin N, ω k :=
  rfl

/-- **Sample second-moment matrix** `(1 / N) • ∑ k : Fin N, ω k (ω k)ᵀ`
(`corollary:finite-sample:SAA`). -/
@[expose]
def sampleSecondMomentMat (N : ℕ) (ω : Fin N → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (N : ℝ)⁻¹ • ∑ k : Fin N, Matrix.of fun i j ↦ ω k i * ω k j

/-- Definitional expansion of `sampleSecondMomentMat`. -/
lemma sampleSecondMomentMat_def (N : ℕ) (ω : Fin N → EuclideanSpace ℝ (Fin n)) :
    sampleSecondMomentMat N ω =
      (N : ℝ)⁻¹ • ∑ k : Fin N, Matrix.of fun i j ↦ ω k i * ω k j :=
  rfl

/-- **Sample covariance matrix** `sampleSecondMomentMat N ω - μHat_N μHat_Nᵀ`
(`corollary:finite-sample:SAA`). -/
@[expose]
def sampleCovMat (N : ℕ) (ω : Fin N → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  sampleSecondMomentMat N ω - Matrix.of fun i j ↦ sampleMeanVec N ω i * sampleMeanVec N ω j

/-- Definitional expansion of `sampleCovMat`. -/
lemma sampleCovMat_def (N : ℕ) (ω : Fin N → EuclideanSpace ℝ (Fin n)) :
    sampleCovMat N ω =
      sampleSecondMomentMat N ω -
        Matrix.of fun i j ↦ sampleMeanVec N ω i * sampleMeanVec N ω j :=
  rfl

theorem measurable_sampleMeanVec (N : ℕ) :
    Measurable (sampleMeanVec N : (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)) :=
  (by
    unfold sampleMeanVec
    fun_prop : Continuous (sampleMeanVec N :
      (Fin N → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))).measurable

theorem measurable_sampleSecondMomentMat (N : ℕ) :
    Measurable (sampleSecondMomentMat N :
      (Fin N → EuclideanSpace ℝ (Fin n)) → Matrix (Fin n) (Fin n) ℝ) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have hfn : (fun ω : Fin N → EuclideanSpace ℝ (Fin n) ↦ sampleSecondMomentMat N ω i j) =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, (ω k).ofLp i * (ω k).ofLp j := by
    ext ω; simp [sampleSecondMomentMat_def, Matrix.sum_apply]
  rw [hfn]
  exact (by fun_prop : Continuous fun ω : Fin N → EuclideanSpace ℝ (Fin n) ↦
    (N : ℝ)⁻¹ * ∑ k : Fin N, (ω k).ofLp i * (ω k).ofLp j).measurable

/-- The empirical covariance matrix `sampleCovMat N ω` is always positive semidefinite. -/
theorem posSemidef_sampleCovMat (N : ℕ) (ω : Fin N → EuclideanSpace ℝ (Fin n)) :
    (sampleCovMat N ω).PosSemidef := by
  rcases eq_or_ne N 0 with rfl | hN
  · have h0 : sampleCovMat 0 ω = 0 := by
      ext i j; simp [sampleCovMat_def, sampleSecondMomentMat_def, sampleMeanVec_def]
    rw [h0]; exact Matrix.PosSemidef.zero
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    let m := sampleMeanVec N ω
    have hm_sum : ∀ i : Fin n, ∑ k : Fin N, ω k i = (N : ℝ) * m i := fun i ↦ by
      have hmi : m i = (N : ℝ)⁻¹ * ∑ k : Fin N, ω k i := by simp [m, sampleMeanVec_def]
      rw [hmi, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
    have hentry : ∀ i j : Fin n, sampleCovMat N ω i j =
        (N : ℝ)⁻¹ * ∑ k : Fin N, (ω k i - m i) * (ω k j - m j) := fun i j ↦ by
      have hexp : ∑ k : Fin N, (ω k i - m i) * (ω k j - m j) =
          (∑ k : Fin N, ω k i * ω k j) - (N : ℝ) * m i * m j := by
        have hpt : ∀ k : Fin N, (ω k i - m i) * (ω k j - m j) =
            ω k i * ω k j - ω k i * m j - m i * ω k j + m i * m j := fun _ ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hm_sum i, hm_sum j]
        ring
      rw [hexp, mul_sub, show (N : ℝ)⁻¹ * ((N : ℝ) * m i * m j) = m i * m j by
        field_simp [hNpos.ne']]
      simp [sampleCovMat_def, sampleSecondMomentMat_def, Matrix.sum_apply, m]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [hentry, mul_comm], fun x ↦ ?_⟩
    have hquad : star x ⬝ᵥ sampleCovMat N ω *ᵥ x =
        (N : ℝ)⁻¹ * ∑ k : Fin N, (∑ i : Fin n, x i * (ω k i - m i)) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, hentry]
      have h1 : ∀ k : Fin N, (∑ i : Fin n, x i * (ω k i - m i)) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, x i * (((ω k i - m i) * (ω k j - m j)) * x j) := fun k ↦ by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [hquad]
    exact mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma trace_sq_le_opNorm_mul_trace {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    (S ^ 2).trace ≤ ‖S‖ * S.trace := by
  let L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
  have hL : L.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hLL : L * L = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hLt : Lᵀ = L := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hL.isHermitian.eq
  have hSt : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hLnorm_sq : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖L.toEuclideanLin v‖ ^ 2 ≤ ‖S‖ * ‖v‖ ^ 2 := fun v ↦ by
    have hinner : ‖L.toEuclideanLin v‖ ^ 2 = ⟪v, S.toEuclideanLin v⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left L.toEuclideanLin,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, hLt, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul, hLL, real_inner_comm]
    rw [hinner]
    calc ⟪v, S.toEuclideanLin v⟫
        ≤ ‖v‖ * ‖S.toEuclideanLin v‖ := real_inner_le_norm v _
      _ ≤ ‖v‖ * (‖S‖ * ‖v‖) := mul_le_mul_of_nonneg_left
          ((S.toEuclideanLin.toContinuousLinearMap).le_opNorm v) (norm_nonneg v)
      _ = ‖S‖ * ‖v‖ ^ 2 := by ring
  have hcol_norm : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n),
      ‖M.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 = ∑ i : Fin n, M i j ^ 2 := fun M j ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (M.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))) i = M i j := by
      simp [Matrix.toLpLin_apply]
    rw [hi, Real.norm_eq_abs, sq_abs]
  have hStr : S.trace = ∑ j : Fin n, ‖L.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 := by
    simp_rw [hcol_norm L]; rw [Finset.sum_comm, ← hLL]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : L j i = L i j := by rw [← Matrix.transpose_apply L, hLt]
    rw [hj, sq]
  have hS2tr : (S ^ 2).trace =
      ∑ j : Fin n, ‖S.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 := by
    simp_rw [hcol_norm S]; rw [Finset.sum_comm, sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : S j i = S i j := by rw [← Matrix.transpose_apply S, hSt]
    rw [hj, sq]
  rw [hS2tr, hStr, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hSL : S.toEuclideanLin (EuclideanSpace.single j 1) =
      L.toEuclideanLin (L.toEuclideanLin (EuclideanSpace.single j 1)) := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hLL]
  rw [hSL]; exact hLnorm_sq _

private lemma hasSubgaussianVectorMGF_sampleMean_sub [NeZero N]
    {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))} (hP : IsSubGaussianDist σSq P)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ α : EuclideanSpace ℝ (Fin n), ‖T.adjoint α‖ ^ 2 * σSq ≤ ‖α‖ ^ 2 * C ^ 2) :
    let μ := ∫ x, x ∂P
    let PN := Measure.pi fun _ : Fin N ↦ P
    ProbabilityTheory.HasSubgaussianVectorMGF
      (fun ω ↦ (N : ℝ)⁻¹ • ∑ k : Fin N, T (ω k - μ)) 0 (C / Real.sqrt N) PN := by
  intro μ PN
  have _ : IsProbabilityMeasure P := hP.mem_M2.1
  have _ : IsProbabilityMeasure PN := inferInstance
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [ProbabilityTheory.hasSubgaussianVectorMGF_iff_hasSubgaussianMGF]
  refine ⟨div_nonneg hC (Real.sqrt_nonneg _), fun α ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := (N : ℝ)⁻¹ • T.adjoint α
  let c0 : ℝ≥0 := ⟨‖v‖ ^ 2 * σSq, mul_nonneg (sq_nonneg _) hP.nonneg⟩
  let Y : Fin N → (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ := fun k ω ↦ ⟪v, ω k - μ⟫
  have hindY : iIndepFun Y PN :=
    (iIndepFun_pi (X := fun _ ↦ (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
      fun _ ↦ aemeasurable_id).comp (fun _ x ↦ ⟪v, x - μ⟫) (fun _ ↦ by fun_prop)
  have hY : ∀ k ∈ (Finset.univ : Finset (Fin N)), HasSubgaussianMGF (Y k) c0 PN := fun k _ ↦ by
    have hpres := measurePreserving_eval (fun _ : Fin N ↦ P) k
    have hbase := (hP.hasSubgaussianVectorMGF).hasSubgaussianMGF_inner v
    have hc_eq : (⟨‖v‖ ^ 2 * Real.sqrt σSq ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩ : ℝ≥0) =
        c0 := by ext; simp [c0, Real.sq_sqrt hP.nonneg]
    rw [hc_eq] at hbase
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (t * ⟪v, x - μ⟫)) :=
        by fun_prop
      have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (t * ⟪v, x - μ⟫)) P :=
        hbase.integrable_exp_mul t
      exact ((integrable_map_measure hm.aestronglyMeasurable hpres.measurable.aemeasurable).mp
        (by rwa [hpres.map_eq])).congr (.of_forall fun _ ↦ rfl)
    · have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (t * ⟪v, x - μ⟫)) :=
        by fun_prop
      rw [mgf]
      have heq : ∫ ω, Real.exp (t * Y k ω) ∂PN = ∫ x, Real.exp (t * ⟪v, x - μ⟫) ∂P := by
        rw [← hpres.map_eq, integral_map hpres.measurable.aemeasurable hm.aestronglyMeasurable]
      exact heq.trans_le (hbase.mgf_le t)
  have hsum_congr : HasSubgaussianMGF
      (fun ω ↦ ⟪α, ((N : ℝ)⁻¹ • ∑ k : Fin N, T (ω k - μ)) - 0⟫) (∑ _k : Fin N, c0) PN := by
    refine (HasSubgaussianMGF.sum_of_iIndepFun hindY hY).congr (.of_forall fun ω ↦ ?_)
    simp only [sub_zero, inner_smul_right, inner_sum, Y, v, inner_smul_left, starRingEnd_apply,
      star_trivial, LinearMap.adjoint_inner_left, Finset.mul_sum]
  have hle_param : ((∑ _k : Fin N, c0 : ℝ≥0) : ℝ) ≤ ‖α‖ ^ 2 * (C / Real.sqrt N) ^ 2 := by
    have hc0_coe : (c0 : ℝ) = ‖v‖ ^ 2 * σSq := rfl
    have hsum_eq : ((∑ _k : Fin N, c0 : ℝ≥0) : ℝ) = (N : ℝ) * (‖v‖ ^ 2 * σSq) := by
      rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hc0_coe]
    have hv_norm : ‖v‖ ^ 2 = (N : ℝ)⁻¹ ^ 2 * ‖T.adjoint α‖ ^ 2 := by
      simp [v, norm_smul, mul_pow]
    rw [hsum_eq, hv_norm, div_pow, Real.sq_sqrt hNpos.le]
    calc (N : ℝ) * ((N : ℝ)⁻¹ ^ 2 * ‖T.adjoint α‖ ^ 2 * σSq)
        = (N : ℝ)⁻¹ * (‖T.adjoint α‖ ^ 2 * σSq) := by field_simp [hNpos.ne']
      _ ≤ (N : ℝ)⁻¹ * (‖α‖ ^ 2 * C ^ 2) :=
          mul_le_mul_of_nonneg_left (hT α) (inv_nonneg.mpr hNpos.le)
      _ = ‖α‖ ^ 2 * (C ^ 2 / (N : ℝ)) := by ring
  refine ⟨fun t ↦ hsum_congr.integrable_exp_mul t, fun t ↦ (hsum_congr.mgf_le t).trans ?_⟩
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle_param (sq_nonneg t)) zero_le_two)

lemma sample_mean_hkz_of_linear [NeZero N]
    {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))} (hP : IsSubGaussianDist σSq P)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (L : Matrix (Fin n) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ α : EuclideanSpace ℝ (Fin n), ‖T.adjoint α‖ ^ 2 * σSq ≤ ‖α‖ ^ 2 * C ^ 2)
    (hLT : ∀ x : EuclideanSpace ℝ (Fin n), L.toEuclideanLin (T x) = x)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : Lᵀ * L = M) (hM_psd : M.PosSemidef)
    {η : ℝ} (hη : η ∈ Set.Ioc 0 1) :
    (Measure.pi fun _ : Fin N ↦ P).real
      {ω | ‖sampleMeanVec N ω - ∫ x, x ∂P‖ ≤
        C * (Real.sqrt (M.trace / N) + Real.sqrt (2 * ‖M‖ * Real.log (1 / η) / N))} ≥ 1 - η := by
  let μ := ∫ x, x ∂P; let PN := Measure.pi fun _ : Fin N ↦ P
  have _ : IsProbabilityMeasure P := hP.mem_M2.1
  have _ : IsProbabilityMeasure PN := inferInstance
  rcases eq_or_lt_of_le hη.2 with rfl | hη1
  · simp only [sub_self]; exact measureReal_nonneg
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hY_sg := hasSubgaussianVectorMGF_sampleMean_sub (N := N) hP T hC hT
    have hLY_eq : ∀ ω : Fin N → EuclideanSpace ℝ (Fin n),
        WithLp.toLp 2 (L *ᵥ ((N : ℝ)⁻¹ • ∑ k : Fin N, T (ω k - μ)).ofLp) =
          sampleMeanVec N ω - μ := fun ω ↦ by
      change L.toEuclideanLin ((N : ℝ)⁻¹ • ∑ k : Fin N, T (ω k - μ)) = sampleMeanVec N ω - μ
      rw [map_smul, map_sum]; simp_rw [hLT]
      ext i
      have hsum_ev : (∑ k : Fin N, (ω k - μ)).ofLp i =
          ∑ k : Fin N, ((ω k).ofLp i - μ.ofLp i) := by
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply]
      have hsum_m : (∑ k : Fin N, ω k).ofLp i = ∑ k : Fin N, (ω k).ofLp i := by
        simp only [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [sampleMeanVec_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hsum_ev, hsum_m, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']
    let t : ℝ := Real.log (1 / η)
    have ht_pos : 0 < t := Real.log_pos (one_lt_one_div hη.1 hη1)
    have hquad := hY_sg.measureReal_quadForm_gt_le L ht_pos.le
    have h0_vec : WithLp.toLp 2 (L *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp) = 0 := by
      ext i; change (L *ᵥ (0 : Fin n → ℝ)) i = 0; simp
    rw [hM, h0_vec, norm_zero, zero_pow two_ne_zero, zero_mul, add_zero] at hquad
    have hquad' : PN.real {ω | ‖sampleMeanVec N ω - μ‖ ^ 2 > (C / Real.sqrt N) ^ 2 *
        (M.trace + 2 * Real.sqrt ((M ^ 2).trace * t) + 2 * ‖M‖ * t)} ≤ η := by
      have hexp : Real.exp (-t) = η := by
        dsimp [t]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη.1]
      rw [← hexp]
      refine hquad.trans_eq' (congrArg PN.real ?_)
      ext ω
      simp only [Set.mem_ofPred_eq]
      dsimp only [μ] at hLY_eq
      rw [hLY_eq ω]
    let R : ℝ := C * (Real.sqrt (M.trace / N) + Real.sqrt (2 * ‖M‖ * t / N))
    have hMtr_nn : 0 ≤ M.trace := hM_psd.trace_nonneg
    have hR_nn : 0 ≤ R := by dsimp [R]; positivity
    have hrad_le : (C / Real.sqrt N) ^ 2 *
        (M.trace + 2 * Real.sqrt ((M ^ 2).trace * t) + 2 * ‖M‖ * t) ≤ R ^ 2 := by
      have hmid : Real.sqrt ((M ^ 2).trace * t) ≤ Real.sqrt M.trace * Real.sqrt (2 * ‖M‖ * t) := by
        rw [← Real.sqrt_mul hMtr_nn]
        refine Real.sqrt_le_sqrt ?_
        have h1 := mul_le_mul_of_nonneg_right (trace_sq_le_opNorm_mul_trace hM_psd) ht_pos.le
        have h2 : 0 ≤ M.trace * ‖M‖ * t := by positivity
        linarith
      have hinner_sq : M.trace + 2 * Real.sqrt ((M ^ 2).trace * t) + 2 * ‖M‖ * t ≤
          (Real.sqrt M.trace + Real.sqrt (2 * ‖M‖ * t)) ^ 2 := by
        nlinarith [Real.sq_sqrt hMtr_nn, Real.sq_sqrt (show 0 ≤ 2 * ‖M‖ * t by positivity)]
      have hR_eq : R = (C / Real.sqrt N) * (Real.sqrt M.trace + Real.sqrt (2 * ‖M‖ * t)) := by
        dsimp only [R]; rw [Real.sqrt_div hMtr_nn, Real.sqrt_div (by positivity)]; ring
      rw [hR_eq, mul_pow]; exact mul_le_mul_of_nonneg_left hinner_sq (sq_nonneg _)
    have hbad_sub : {ω : Fin N → EuclideanSpace ℝ (Fin n) | R < ‖sampleMeanVec N ω - μ‖} ⊆
        {ω | ‖sampleMeanVec N ω - μ‖ ^ 2 > (C / Real.sqrt N) ^ 2 *
          (M.trace + 2 * Real.sqrt ((M ^ 2).trace * t) + 2 * ‖M‖ * t)} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, gt_iff_lt] at hω ⊢
      exact hrad_le.trans_lt (pow_lt_pow_left₀ hω hR_nn two_ne_zero)
    have hmeas_good : MeasurableSet
        {ω : Fin N → EuclideanSpace ℝ (Fin n) | ‖sampleMeanVec N ω - μ‖ ≤ R} :=
      measurableSet_le
        (continuous_norm.measurable.comp ((measurable_sampleMeanVec N).sub measurable_const))
        measurable_const
    have hbad_le : PN.real
        ({ω : Fin N → EuclideanSpace ℝ (Fin n) | ‖sampleMeanVec N ω - μ‖ ≤ R})ᶜ ≤ η := by
      rw [show ({ω : Fin N → EuclideanSpace ℝ (Fin n) | ‖sampleMeanVec N ω - μ‖ ≤ R})ᶜ =
          {ω | R < ‖sampleMeanVec N ω - μ‖} by ext ω; simp [not_le]]
      exact (measureReal_mono hbad_sub).trans hquad'
    rw [measureReal_compl hmeas_good, probReal_univ] at hbad_le; linarith

/-- **Explicit form of repaired Lemma 5 (`lemma:sample-mean`)**: with
`C = √(σ² / λ_min(S))`, for every `η ∈ (0, 1]`, the sample mean concentrates within
`C * (√(Tr(S) / N) + √(2 ‖S‖ log(1 / η) / N))` with probability at least `1 - η`. -/
theorem sample_mean_concentration_explicit [NeZero n] [NeZero N]
    {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : IsSubGaussianDist σSq P) (hσ : 0 < σSq)
    (hS : (TauCeti.covMatrix P).PosDef) :
    let μ := ∫ x, x ∂P
    let S := TauCeti.covMatrix P
    let lamMin := hS.posSemidef.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let C := Real.sqrt (σSq / lamMin)
    0 < C ∧ ∀ η ∈ Set.Ioc 0 1,
      (Measure.pi fun _ : Fin N ↦ P).real
        {ω | ‖sampleMeanVec N ω - μ‖ ≤
          C * (Real.sqrt (S.trace / N) +
            Real.sqrt (2 * ‖S‖ * Real.log (1 / η) / N))} ≥ 1 - η := by
  let S := TauCeti.covMatrix P
  have hSh : S.IsHermitian := hS.posSemidef.isHermitian
  let idxMin : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let lamMin := hSh.eigenvalues₀ idxMin
  have hlamPos : 0 < lamMin := (frobenius_sqrt_sub_sqrt_le hS.posSemidef hS).1
  let C := Real.sqrt (σSq / lamMin)
  have hCpos : 0 < C := Real.sqrt_pos.mpr (div_pos hσ hlamPos)
  refine ⟨hCpos, fun η hη ↦ ?_⟩
  let b := hSh.eigenvectorBasis; let ev := hSh.eigenvalues
  have hev_ge : ∀ i : Fin n, lamMin ≤ ev i := fun i ↦ by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have hi : ev i = hSh.eigenvalues₀ (e.symm i) := by
      simpa only [e, Equiv.apply_symm_apply] using
        Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hSh (e.symm i)
    rw [hi]
    exact Matrix.IsHermitian.eigenvalues₀_antitone hSh
      (by rw [Fin.le_def]; dsimp [idxMin]; have := (e.symm i).isLt; omega)
  have hev_pos : ∀ i : Fin n, 0 < ev i := fun i ↦ hlamPos.trans_le (hev_ge i)
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ ∑ i : Fin n, ((Real.sqrt (ev i))⁻¹ * ⟪b i, x⟫) • b i
      map_add' := fun x y ↦ by
        simp_rw [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul]; congr 1; ring }
  have hT_symm : T.adjoint = T := by
    apply LinearMap.ext; intro x; apply ext_inner_left ℝ; intro y
    rw [LinearMap.adjoint_inner_right]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, sum_inner, inner_smul_right,
      inner_smul_left, starRingEnd_apply, star_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) y]; ring
  have hT_norm : ∀ α : EuclideanSpace ℝ (Fin n), ‖T.adjoint α‖ ^ 2 * σSq ≤ ‖α‖ ^ 2 * C ^ 2 := by
    intro α; rw [hT_symm]
    have hcoord : ∀ j : Fin n, ⟪b j, T α⟫ = (Real.sqrt (ev j))⁻¹ * ⟪b j, α⟫ := fun j ↦ by
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single j]
      · simp [b.orthonormal.1 j]
      · intro i _ hij; rw [b.orthonormal.2 hij.symm, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hnormT : ‖T α‖ ^ 2 = ∑ j : Fin n, (ev j)⁻¹ * ⟪b j, α⟫ ^ 2 := by
      rw [show ‖T α‖ ^ 2 = ∑ j : Fin n, ⟪b j, T α⟫ ^ 2 by
        simpa only [real_inner_comm] using (b.sum_sq_inner_right (T α)).symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcoord j, mul_pow, inv_pow, Real.sq_sqrt (hev_pos j).le]
    have hnorm_le : ‖T α‖ ^ 2 ≤ lamMin⁻¹ * ‖α‖ ^ 2 := by
      rw [hnormT, show ‖α‖ ^ 2 = ∑ j : Fin n, ⟪b j, α⟫ ^ 2 by
        simpa only [real_inner_comm] using (b.sum_sq_inner_right α).symm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (inv_anti₀ hlamPos (hev_ge j)) (sq_nonneg _)
    rw [show C ^ 2 = σSq / lamMin from Real.sq_sqrt (div_nonneg hσ.le hlamPos.le)]
    calc ‖T α‖ ^ 2 * σSq ≤ (lamMin⁻¹ * ‖α‖ ^ 2) * σSq :=
          mul_le_mul_of_nonneg_right hnorm_le hσ.le
      _ = ‖α‖ ^ 2 * (σSq / lamMin) := by ring
  let L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
  have hLtL : Lᵀ * L = S := by
    have hLt : Lᵀ = L := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    rw [hLt]; exact CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hLT_inv : ∀ x : EuclideanSpace ℝ (Fin n), L.toEuclideanLin (T x) = x := fun x ↦ by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    have hterm : ∀ i : Fin n,
        ((Real.sqrt (ev i))⁻¹ * ⟪b i, x⟫) • L.toEuclideanLin (b i) = (b.repr x).ofLp i • b i :=
      fun i ↦ by
        rw [cfc_sqrt_toEuclideanLin_eigenvectorBasis hS.posSemidef i, smul_smul, b.repr_apply_apply]
        congr 1; have hsq_pos : 0 < Real.sqrt (ev i) := Real.sqrt_pos.mpr (hev_pos i)
        change ((Real.sqrt (ev i))⁻¹ * ⟪b i, x⟫) * Real.sqrt (ev i) = ⟪b i, x⟫
        field_simp [hsq_pos.ne']
    simp_rw [hterm]; exact b.sum_repr x
  exact sample_mean_hkz_of_linear (N := N) hP T L hCpos.le hT_norm hLT_inv hLtL hS.posSemidef hη

/-- **Lemma 5 (`lemma:sample-mean`, repaired) — Concentration inequality for the sample mean**:
if `P` is sub-Gaussian with variance proxy `σSq > 0`, mean `μ`, and covariance `S ≻ 0`
(`[NeZero n]`, `[NeZero N]`), then there exists `C > 0` with `C ≤ √(σSq / λ_min(S))` such that
`P^N { ‖μHat_N - μ‖ ≤ C * (√(Tr(S) / N) + √(2 ‖S‖ log(1 / η) / N)) } ≥ 1 - η` for every
`η ∈ (0, 1]`. (Repairs `arxiv.tex:1703, 1713`, which claimed `C ≤ σ / √‖S‖`.) -/
theorem sample_mean_concentration [NeZero n] [NeZero N]
    {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : IsSubGaussianDist σSq P) (hσ : 0 < σSq)
    (hS : (TauCeti.covMatrix P).PosDef) :
    let μ := ∫ x, x ∂P
    let S := TauCeti.covMatrix P
    let lamMin := hS.posSemidef.isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    ∃ C : ℝ, 0 < C ∧ C ≤ Real.sqrt (σSq / lamMin) ∧
      ∀ η ∈ Set.Ioc 0 1,
        (Measure.pi fun _ : Fin N ↦ P).real
          {ω | ‖sampleMeanVec N ω - μ‖ ≤
            C * (Real.sqrt (S.trace / N) +
              Real.sqrt (2 * ‖S‖ * Real.log (1 / η) / N))} ≥ 1 - η := by
  obtain ⟨hCpos, hconc⟩ := sample_mean_concentration_explicit (N := N) hP hσ hS
  exact ⟨_, hCpos, le_rfl, hconc⟩

end SampleMeanConcentration

end Papers.arxiv_2112_09959

end
