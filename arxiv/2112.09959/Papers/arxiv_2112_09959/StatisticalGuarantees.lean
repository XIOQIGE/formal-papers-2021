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

public import Papers.arxiv_2112_09959.SampleMeanConcentration
public import Papers.arxiv_2112_09959.SubGaussianFiniteSample

import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Probability.Moments.SubExponential

/-!
# Sample Second-Moment Concentration and Empirical Gelbrich Guarantees

Formalization of the sample second-moment concentration inequality (`lemma:sample-cov`, repaired)
and empirical Gelbrich SAA guarantee (`corollary:finite-sample:SAA`) of Nguyen, Shafiee,
Filipović, and Kuhn, *"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`), proved
under standard Lean axioms:

- **Centered and uncentered sample second-moment concentration (`lemma:sample-cov`,
  `arxiv.tex:1741–1761`; see `README.md` Note 4)**:
  `centered_sample_second_moment_concentration`, `sample_second_moment_concentration`.
- **Corollary 2 (`corollary:finite-sample:SAA`, `arxiv.tex:507–518`)**:
  `empirical_gelbrich_concentration`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section SampleSecondMomentAndSAA

open scoped Matrix.Norms.L2Operator NNReal

private lemma half_le_log_two_and_one_le_log_81 :
    (1 / 2 : ℝ) ≤ Real.log 2 ∧ (1 : ℝ) ≤ Real.log 81 := by
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have h2 : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  refine ⟨by rw [← Real.exp_le_exp, Real.exp_log zero_lt_two]; exact hexp_half, ?_⟩
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
  have hexp1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

private lemma measureReal_biUnion_le_sum {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset α) (E : α → Set Ω) :
    μ.real (⋃ a ∈ s, E a) ≤ ∑ a ∈ s, μ.real (E a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le (E a) (⋃ x ∈ s, E x)).trans (add_le_add_right ih _)

private lemma opNorm_matrix_continuous {n : ℕ} :
    Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ ‖X‖) := by
  let clm : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun X ↦ X.toEuclideanLin.toContinuousLinearMap
      map_add' := fun X Y ↦ by ext x i; simp [Matrix.toLpLin_apply]
      map_smul' := fun c X ↦ by ext x i; simp [Matrix.toLpLin_apply] }
  refine (continuous_norm.comp clm.continuous_of_finiteDimensional).congr fun X ↦ ?_
  change ‖X.toEuclideanLin.toContinuousLinearMap‖ = ‖X‖; exact (Matrix.l2_opNorm_def X).symm

private lemma opNorm_outer_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.of fun i j ↦ x i * y j‖ ≤ ‖x‖ * ‖y‖ := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ x i * y j
  rw [Matrix.l2_opNorm_def M]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg x) (norm_nonneg y))
    fun z ↦ ?_
  have hMz : M.toEuclideanLin z = ⟪y, z⟫ • x := by
    ext i
    simp only [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖M.toEuclideanLin z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖
  rw [hMz, norm_smul, Real.norm_eq_abs]
  calc |⟪y, z⟫| * ‖x‖ ≤ (‖y‖ * ‖z‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm y z) (norm_nonneg x)
    _ = ‖x‖ * ‖y‖ * ‖z‖ := by ring

private lemma unwhitened_sample_mean_concentration {n N : ℕ} [NeZero N]
    {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : IsSubGaussianDist σSq P) (hσ : 0 < σSq) {η : ℝ} (hη : η ∈ Set.Ioc 0 1) :
    (Measure.pi fun _ : Fin N ↦ P).real
      {ω | ‖sampleMeanVec N ω - ∫ x, x ∂P‖ ≤
        Real.sqrt σSq * (Real.sqrt (n / N) + Real.sqrt (2 * Real.log (1 / η) / N))} ≥ 1 - η := by
  have _ : IsProbabilityMeasure P := hP.mem_M2.1
  have hid_adj : (LinearMap.id :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).adjoint = LinearMap.id := by
    apply LinearMap.ext; intro x; apply ext_inner_left ℝ; intro y
    rw [LinearMap.adjoint_inner_right]; rfl
  let I_mat : Matrix (Fin n) (Fin n) ℝ := 1
  have hbase := sample_mean_hkz_of_linear (N := N) hP LinearMap.id I_mat (Real.sqrt_nonneg σSq)
    (fun α ↦ by rw [hid_adj, Real.sq_sqrt hσ.le]; rfl) (fun x ↦ by simp [I_mat])
    (by simp [I_mat]) Matrix.PosSemidef.one hη
  have hInorm : ‖I_mat‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def I_mat]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖I_mat.toEuclideanLin z‖ ≤ 1 * ‖z‖; simp [I_mat]
  have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg (one_le_one_div hη.1 hη.2)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine hbase.trans (measureReal_mono fun ω (hω : ‖sampleMeanVec N ω - ∫ x, x ∂P‖ ≤ _) ↦ ?_)
  refine hω.trans ?_
  rw [show I_mat.trace = (n : ℝ) by simp [I_mat]]
  refine mul_le_mul_of_nonneg_left (add_le_add_right (Real.sqrt_le_sqrt ?_) _) (Real.sqrt_nonneg _)
  exact div_le_div_of_nonneg_right (by nlinarith) hNpos.le

private lemma inner_sub_eLuxemburgNorm_two_le {n : ℕ}
    {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : IsSubGaussianDist σSq P) (hσ : 0 < σSq)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 2)
      (fun x ↦ ⟪u, x - ∫ y, y ∂P⟫) P ≤ ENNReal.ofReal (Real.sqrt 6 * Real.sqrt σSq) := by
  have _ : IsProbabilityMeasure P := hP.mem_M2.1
  let μ := ∫ y, y ∂P
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪u, x - μ⟫) P :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪u, x - μ⟫).aestronglyMeasurable
  have htail : ∀ t : ℝ, 0 ≤ t →
      P {x | t ≤ ‖⟪u, x - μ⟫‖} ≤
        ENNReal.ofReal (2 * Real.exp (-((t / Real.sqrt (2 * σSq)) ^ 2))) := fun t ht ↦ by
    have h1 := hP.measureReal_inner_sub_ge_le u ht
    have h2 := hP.measureReal_inner_sub_ge_le (-u) ht
    rw [hu, one_pow, one_mul] at h1; rw [norm_neg, hu, one_pow, one_mul] at h2
    have hsub : {x : EuclideanSpace ℝ (Fin n) | t ≤ ‖⟪u, x - μ⟫‖} ⊆
        {x | t ≤ ⟪u, x - μ⟫} ∪ {x | t ≤ ⟪-u, x - μ⟫} := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_union, inner_neg_left] at hx ⊢
      rcases le_total 0 ⟪u, x - μ⟫ with hnn | hnp
      · left; rwa [abs_of_nonneg hnn] at hx
      · right; rwa [abs_of_nonpos hnp] at hx
    have hexp_eq : -t ^ 2 / (2 * σSq) = -((t / Real.sqrt (2 * σSq)) ^ 2) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hexp_eq] at h1 h2
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal
      ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith)))
  refine (ProbabilityTheory.eLuxemburgNorm_expPowerYoung_two_le_of_tail hmeas zero_lt_two
    (Real.sqrt_pos.mpr (by positivity)) htail).trans_eq ?_
  congr 1
  rw [Real.sqrt_mul zero_le_two, ← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 + 2)]
  norm_num

private lemma centered_quad_orlicz_bound {n : ℕ}
    {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : IsSubGaussianDist σSq P) (hσ : 0 < σSq)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    let μ := ∫ y, y ∂P
    let S := TauCeti.covMatrix P
    let W : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ ⟪v, x - μ⟫ * ⟪u, x - μ⟫ - ⟪v, S.toEuclideanLin u⟫
    ∫ x, W x ∂P = 0 ∧
      MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 1) W P ≤
        ENNReal.ofReal (18 * σSq) := by
  let μ := ∫ y, y ∂P; let S := TauCeti.covMatrix P
  let Uf : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪u, x - μ⟫
  let Vf : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪v, x - μ⟫
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Vf x * Uf x - ⟪v, S.toEuclideanLin u⟫
  have _ : IsProbabilityMeasure P := hP.mem_M2.1
  have hU_meas : AEStronglyMeasurable Uf P := (by fun_prop : Continuous Uf).aestronglyMeasurable
  have hV_meas : AEStronglyMeasurable Vf P := (by fun_prop : Continuous Vf).aestronglyMeasurable
  have hUV_norm : MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 1)
      (fun x ↦ Vf x * Uf x) P ≤ ENNReal.ofReal (6 * σSq) := by
    refine (ProbabilityTheory.eLuxemburgNorm_expPowerYoung_one_mul_le hV_meas hU_meas).trans ?_
    refine (mul_le_mul' (inner_sub_eLuxemburgNorm_two_le hP hσ hv)
      (inner_sub_eLuxemburgNorm_two_le hP hσ hu)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.mul_self_sqrt hσ.le]
  have hUV_int : Integrable (fun x ↦ Vf x * Uf x) P :=
    ((innerSL ℝ v).comp_memLp' (hP.mem_M2.2.sub (memLp_const μ))).integrable_mul
      ((innerSL ℝ u).comp_memLp' (hP.mem_M2.2.sub (memLp_const μ)))
  have hmean_UV : ∫ x, Vf x * Uf x ∂P = ⟪v, S.toEuclideanLin u⟫ := by
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ v i * u j
    have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix P
      hP.mem_M2.2 B
    have hlhs : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪B.toEuclideanLin (x - μ), x - μ⟫) =
        fun x ↦ Vf x * Uf x := by
      ext x
      simp only [Vf, Uf, B, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hrhs : (B * S).trace = ⟪v, S.toEuclideanLin u⟫ := by
      simp only [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomm : S j i = S i j := TauCeti.covMatrix_apply_comm P j i
      rw [hcomm]; ring
    rwa [hlhs, hrhs] at htr
  have habs_S : |⟪v, S.toEuclideanLin u⟫| ≤ 6 * σSq := by
    set c : ℝ≥0 := ⟨6 * σSq, by positivity⟩
    have hc_pos : 0 < c := NNReal.coe_pos.mp (by change 0 < 6 * σSq; positivity)
    have hUV_coe : MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 1)
        (fun x ↦ Vf x * Uf x) P ≤ (c : ℝ≥0∞) := by
      rwa [show (c : ℝ≥0∞) = ENNReal.ofReal (6 * σSq) from
        (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm]
    have hmod : ∫⁻ x, ProbabilityTheory.expPowerYoung 1 (‖Vf x * Uf x‖₊ / c) ∂P ≤ 1 :=
      (MeasureTheory.eLuxemburgNorm_le_coe_iff
        (ProbabilityTheory.isYoungFunction_expPowerYoung le_rfl)
        (hV_meas.mul hU_meas) hc_pos).mp hUV_coe
    have hlin_le : ∫⁻ x, ENNReal.ofReal (|Vf x * Uf x| / (6 * σSq)) ∂P ≤ 1 := by
      refine (lintegral_mono fun x ↦ ?_).trans hmod
      rw [ProbabilityTheory.expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        Real.rpow_one]
      have hcoe : (c : ℝ) = 6 * σSq := rfl
      rw [hcoe]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (|Vf x * Uf x| / (6 * σSq))])
    have hto := ENNReal.toReal_mono ENNReal.one_ne_top
      ((ofReal_integral_eq_lintegral_ofReal (hUV_int.abs.div_const _)
        (ae_of_all _ fun _ ↦ by positivity)).trans_le hlin_le)
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), ENNReal.toReal_one,
      integral_div, div_le_one (by positivity)] at hto
    exact (hmean_UV ▸ abs_integral_le_integral_abs).trans hto
  refine ⟨by
    dsimp only [W]; rw [integral_sub hUV_int (integrable_const _), hmean_UV, integral_const,
      probReal_univ, one_smul, sub_self], ?_⟩
  have hW_eq : (fun x ↦ ⟪v, x - μ⟫ * ⟪u, x - μ⟫ - ⟪v, S.toEuclideanLin u⟫) =
      (fun x ↦ Vf x * Uf x) + fun _ ↦ -⟪v, S.toEuclideanLin u⟫ := by
    ext x; simp [Vf, Uf, sub_eq_add_neg]
  change MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 1)
    (fun x ↦ ⟪v, x - μ⟫ * ⟪u, x - μ⟫ - ⟪v, S.toEuclideanLin u⟫) P ≤ ENNReal.ofReal (18 * σSq)
  rw [hW_eq]
  refine (MeasureTheory.eLuxemburgNorm_add_le
    (ProbabilityTheory.isYoungFunction_expPowerYoung le_rfl)
    (hV_meas.mul hU_meas) aestronglyMeasurable_const).trans ?_
  refine (add_le_add hUV_norm
    (ProbabilityTheory.eLuxemburgNorm_expPowerYoung_one_const (-⟪v, S.toEuclideanLin u⟫))).trans ?_
  rw [abs_neg, ← ENNReal.ofReal_add (by positivity)
    (div_nonneg (abs_nonneg _) (Real.log_nonneg one_le_two))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiv : |⟪v, S.toEuclideanLin u⟫| / Real.log 2 ≤ (6 * σSq) / (1 / 2 : ℝ) :=
    (div_le_div_of_nonneg_right habs_S (Real.log_pos one_lt_two).le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) half_le_log_two_and_one_le_log_81.1)
  linarith

private lemma centered_sample_second_moment_concentration_explicit
    {n N : ℕ} [NeZero N] {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : IsSubGaussianDist σSq P) (hσ : 0 < σSq) {η : ℝ} (hη : η ∈ Set.Ioc 0 1) :
    (Measure.pi fun _ : Fin N ↦ P).real
      {ω | ‖((N : ℝ)⁻¹ • ∑ k : Fin N,
          Matrix.of fun i j ↦ (ω k - ∫ x, x ∂P) i * (ω k - ∫ x, x ∂P) j) - TauCeti.covMatrix P‖ ≤
        σSq * (432 * Real.log 81) * (Real.sqrt (n / N) + n / N) +
          σSq * (Real.sqrt (Real.log (2 / η) / ((432 ^ 2 : ℝ)⁻¹ * N)) +
            Real.log (2 / η) / ((432 ^ 2 : ℝ)⁻¹ * N))} ≥ 1 - η := by
  let μ := ∫ x, x ∂P; let S := TauCeti.covMatrix P
  let C₁ : ℝ := 432 * Real.log 81; let C₃ : ℝ := (432 ^ 2 : ℝ)⁻¹
  let PN := Measure.pi fun _ : Fin N ↦ P
  have _ : IsProbabilityMeasure P := hP.mem_M2.1
  have _ : IsProbabilityMeasure PN := inferInstance
  have hlog2_pos : 0 < Real.log (2 / η) :=
    Real.log_pos ((lt_div_iff₀ hη.1).mpr (by linarith [hη.2]))
  have hlog81_ge1 : (1 : ℝ) ≤ Real.log 81 := half_le_log_two_and_one_le_log_81.2
  let R : ℝ := σSq * C₁ * (Real.sqrt (n / N) + n / N) +
    σSq * (Real.sqrt (Real.log (2 / η) / (C₃ * N)) + Real.log (2 / η) / (C₃ * N))
  change PN.real {ω | ‖((N : ℝ)⁻¹ • ∑ k : Fin N,
      Matrix.of fun i j ↦ (ω k - μ) i * (ω k - μ) j) - S‖ ≤ R} ≥ 1 - η
  rcases eq_or_ne n 0 with rfl | hn
  · have huniv : {ω : Fin N → EuclideanSpace ℝ (Fin 0) |
        ‖((N : ℝ)⁻¹ • ∑ k : Fin N,
            Matrix.of fun i j ↦ (ω k - μ) i * (ω k - μ) j) - S‖ ≤ R} = Set.univ := by
      ext ω
      have h0 : ((N : ℝ)⁻¹ • ∑ k : Fin N,
          Matrix.of fun i j : Fin 0 ↦ (ω k - μ) i * (ω k - μ) j) - S = 0 := by
        ext i; exact Fin.elim0 i
      simpa only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, h0, norm_zero] using
        (by dsimp [R, C₁, C₃]; positivity : 0 ≤ R)
    rw [huniv, probReal_univ]; linarith [hη.1]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    obtain ⟨N_net, hN_sph, hN_cov, hN_card⟩ :=
      ProbabilityTheory.exists_finset_isCover_sphere_euclideanSpace n
        (η := (1 / 4 : ℝ≥0)) (by norm_num)
    rw [show (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) = 9 by norm_num] at hN_card
    let x : ℝ := (n : ℝ) * Real.log 81 + Real.log (2 / η)
    have hx_pos : 0 < x := by
      have : 0 ≤ (n : ℝ) * Real.log 81 := mul_nonneg (Nat.cast_nonneg n) (by linarith)
      dsimp [x]; linarith
    let M₀ : ℝ := 216 * σSq * (Real.sqrt (x / N) + x / N)
    let B : (Fin N → EuclideanSpace ℝ (Fin n)) → Matrix (Fin n) (Fin n) ℝ := fun ω ↦
      ((N : ℝ)⁻¹ • ∑ k : Fin N, Matrix.of fun i j ↦ (ω k - μ) i * (ω k - μ) j) - S
    have hB_meas : Measurable B := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      rw [show (fun ω ↦ B ω i j) = fun ω ↦
          (N : ℝ)⁻¹ * (∑ k : Fin N, ((ω k).ofLp i - μ.ofLp i) * ((ω k).ofLp j - μ.ofLp j)) -
            S i j by ext ω; simp [B, Matrix.sum_apply]]
      exact (by fun_prop : Continuous _).measurable
    have h2M₀_le_R : 2 * M₀ ≤ R := by
      have hsqrt_add : Real.sqrt (x / N) ≤
          Real.sqrt ((n : ℝ) * Real.log 81 / N) + Real.sqrt (Real.log (2 / η) / N) := by
        rw [show x / N = (n : ℝ) * Real.log 81 / N + Real.log (2 / η) / N by dsimp [x]; ring]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) * Real.log 81 / N by positivity),
          Real.sq_sqrt (show 0 ≤ Real.log (2 / η) / N by positivity),
          Real.sqrt_nonneg ((n : ℝ) * Real.log 81 / N), Real.sqrt_nonneg (Real.log (2 / η) / N)]
      have hsqrt_81 : Real.sqrt ((n : ℝ) * Real.log 81 / N) ≤ Real.log 81 * Real.sqrt (n / N) := by
        rw [show (n : ℝ) * Real.log 81 / N = Real.log 81 * (n / N) by ring,
          Real.sqrt_mul (by linarith)]
        exact mul_le_mul_of_nonneg_right
          (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) (Real.sqrt_nonneg _)
      have hsqrt_C₃ : 432 * Real.sqrt (Real.log (2 / η) / N) =
          Real.sqrt (Real.log (2 / η) / (C₃ * N)) := by
        dsimp [C₃]; rw [inv_mul_eq_div, div_div_eq_mul_div, mul_comm (Real.log (2 / η)),
          mul_div_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have hlin_C₃ : 432 * (Real.log (2 / η) / N) ≤ Real.log (2 / η) / (C₃ * N) := by
        dsimp [C₃]; rw [inv_mul_eq_div, div_div_eq_mul_div, mul_comm (Real.log (2 / η)),
          mul_div_assoc]; nlinarith [div_pos hlog2_pos hNpos]
      have hlin_x : x / N = Real.log 81 * (n / N) + Real.log (2 / η) / N := by dsimp [x]; ring
      dsimp only [M₀, R, C₁]; nlinarith
    let E_pair : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
        Set (Fin N → EuclideanSpace ℝ (Fin n)) :=
      fun p ↦ {ω | M₀ < |⟪p.1, (B ω).toEuclideanLin p.2⟫|}
    have hpair_tail : ∀ p ∈ N_net ×ˢ N_net, PN.real (E_pair p) ≤ 2 * Real.exp (-x) := by
      rintro ⟨v, u⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hv_mem, hu_mem⟩
      obtain ⟨hW_mean, hW_norm⟩ := centered_quad_orlicz_bound hP hσ
        (mem_sphere_zero_iff_norm.mp (hN_sph hu_mem)) (mem_sphere_zero_iff_norm.mp (hN_sph hv_mem))
      let W : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun z ↦ ⟪v, z - μ⟫ * ⟪u, z - μ⟫ - ⟪v, S.toEuclideanLin u⟫
      let X : Fin N → (Fin N → EuclideanSpace ℝ (Fin n)) → ℝ := fun k ω ↦ W (ω k)
      have hW_meas : Measurable W := (by fun_prop : Continuous W).measurable
      have hindX : iIndepFun X PN :=
        (iIndepFun_pi (X := fun _ ↦ (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
          fun _ ↦ aemeasurable_id).comp (fun _ ↦ W) (fun _ ↦ hW_meas)
      have hX_aesm : ∀ k : Fin N, AEStronglyMeasurable (X k) PN :=
        fun k ↦ (hW_meas.comp (measurable_pi_apply k)).aestronglyMeasurable
      have hX_mean : ∀ k : Fin N, ∫ ω, X k ω ∂PN = 0 := fun k ↦ by
        have hpres := measurePreserving_eval (fun _ : Fin N ↦ P) k
        have heq : ∫ ω, X k ω ∂PN = ∫ z, W z ∂P := by
          rw [← hpres.map_eq,
            integral_map hpres.measurable.aemeasurable hW_meas.aestronglyMeasurable]
        exact heq.trans hW_mean
      have hX_norm : ∀ k : Fin N,
          MeasureTheory.eLuxemburgNorm (ProbabilityTheory.expPowerYoung 1) (X k) PN ≤
            ENNReal.ofReal (18 * σSq) := fun k ↦ by
        have hpres := measurePreserving_eval (fun _ : Fin N ↦ P) k
        set c : ℝ≥0 := ⟨18 * σSq, by positivity⟩
        have hc_pos : 0 < c := NNReal.coe_pos.mp (by change 0 < 18 * σSq; positivity)
        have hc_eq : (c : ℝ≥0∞) = ENNReal.ofReal (18 * σSq) :=
          (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
        have hY1 := ProbabilityTheory.isYoungFunction_expPowerYoung (p := 1) le_rfl
        have hmodP : ∫⁻ z, ProbabilityTheory.expPowerYoung 1 (‖W z‖₊ / c) ∂P ≤ 1 :=
          (MeasureTheory.eLuxemburgNorm_le_coe_iff hY1 hW_meas.aestronglyMeasurable hc_pos).mp
            (hc_eq ▸ hW_norm)
        have hm_phi : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
            ProbabilityTheory.expPowerYoung 1 (‖W z‖₊ / c)) :=
          hY1.measurable.comp (hW_meas.nnNorm.div_const c)
        have hmodPN : ∫⁻ ω, ProbabilityTheory.expPowerYoung 1 (‖X k ω‖₊ / c) ∂PN ≤ 1 := by
          simpa only [X, Function.comp_def] using (hpres.lintegral_comp hm_phi).trans_le hmodP
        exact hc_eq ▸ (MeasureTheory.eLuxemburgNorm_le_coe_iff hY1 (hX_aesm k) hc_pos).mpr hmodPN
      have hbern := ProbabilityTheory.bernstein_orliczPsi1_tail NeZero.one_le
        (by positivity : 0 < 18 * σSq) hx_pos hindX hX_aesm hX_mean hX_norm
      have hsum_eq : ∀ ω : Fin N → EuclideanSpace ℝ (Fin n),
          ⟪v, (B ω).toEuclideanLin u⟫ = (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω := fun ω ↦ by
        have hterm : ∀ k : Fin N,
            ⟪v, (Matrix.of fun i j : Fin n ↦ (ω k - μ) i * (ω k - μ) j).toEuclideanLin u⟫ =
              ⟪v, ω k - μ⟫ * ⟪u, ω k - μ⟫ := fun k ↦ by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, Matrix.of_apply]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hlin : (B ω).toEuclideanLin u = (N : ℝ)⁻¹ • (∑ k : Fin N,
            (Matrix.of fun i j ↦ (ω k - μ) i * (ω k - μ) j).toEuclideanLin u) -
            S.toEuclideanLin u := by
          ext i
          simp only [B, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
            Finset.sum_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply]
          simp_rw [sub_mul]
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hlin, inner_sub_right, inner_smul_right, inner_sum]; simp_rw [hterm]
        simp only [X, W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']
      rw [show E_pair (v, u) = {ω | 12 * (18 * σSq) * (Real.sqrt (x / N) + x / N) <
          |(N : ℝ)⁻¹ * ∑ k : Fin N, X k ω|} by
        ext ω; simp only [E_pair, Set.mem_ofPred_eq, hsum_eq ω]
        dsimp only [M₀]; rw [show (216 : ℝ) * σSq = 12 * (18 * σSq) by ring]]
      exact hbern
    have hbad_sub : {ω : Fin N → EuclideanSpace ℝ (Fin n) | R < ‖B ω‖} ⊆
        ⋃ p ∈ N_net ×ˢ N_net, E_pair p := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω; by_contra hnot
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and, E_pair, Set.mem_ofPred_eq,
        not_lt] at hnot
      have hop := ContinuousLinearMap.opNorm_le_of_isCover_sphere
        ((B ω).toEuclideanLin.toContinuousLinearMap) (η := (1 / 4 : ℝ≥0)) (by norm_num)
        (by dsimp [M₀]; positivity) (hN_sph.trans Metric.sphere_subset_closedBall)
        (fun u hu v hv ↦ hnot (v, u) (Finset.mk_mem_product hv hu)) hN_cov hN_cov
      have hBnorm : ‖(B ω).toEuclideanLin.toContinuousLinearMap‖ = ‖B ω‖ :=
        (Matrix.l2_opNorm_def (B ω)).symm
      rw [show (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ))⁻¹ = 2 by norm_num, hBnorm] at hop
      linarith
    have hunion_le : PN.real (⋃ p ∈ N_net ×ˢ N_net, E_pair p) ≤ η := by
      calc PN.real (⋃ p ∈ N_net ×ˢ N_net, E_pair p)
          ≤ ∑ p ∈ N_net ×ˢ N_net, PN.real (E_pair p) := measureReal_biUnion_le_sum PN _ _
        _ ≤ ∑ _p ∈ N_net ×ˢ N_net, 2 * Real.exp (-x) := Finset.sum_le_sum hpair_tail
        _ = ((N_net ×ˢ N_net).card : ℝ) * (2 * Real.exp (-x)) := by simp
        _ ≤ (81 : ℝ) ^ n * (2 * Real.exp (-x)) := by
            have hcp : ((N_net ×ˢ N_net).card : ℝ) ≤ (81 : ℝ) ^ n := by
              rw [Finset.card_product, Nat.cast_mul]
              exact (mul_le_mul hN_card hN_card (Nat.cast_nonneg _) (by positivity)).trans_eq
                (by rw [← mul_pow]; norm_num)
            exact mul_le_mul_of_nonneg_right hcp (by positivity)
        _ = η := by
            dsimp only [x]
            have hexp81 : Real.exp ((n : ℝ) * Real.log 81) = (81 : ℝ) ^ n := by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
            rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
              Real.exp_log (div_pos zero_lt_two hη.1), hexp81]
            field_simp [hη.1.ne']
    have hbad_le : PN.real ({ω | ‖B ω‖ ≤ R})ᶜ ≤ η := by
      rw [show ({ω | ‖B ω‖ ≤ R})ᶜ = {ω | R < ‖B ω‖} by ext ω; simp [not_le]]
      exact (measureReal_mono hbad_sub (measure_ne_top PN _)).trans hunion_le
    have hmeas_B : MeasurableSet {ω | ‖B ω‖ ≤ R} :=
      measurableSet_le (opNorm_matrix_continuous.measurable.comp hB_meas) measurable_const
    rw [measureReal_compl hmeas_B, probReal_univ] at hbad_le
    linarith

/-- **Centered sample covariance concentration**:
there exist universal constants `C₁ > 0`, `C₂ ≥ 1`, `C₃ > 0` (independent of `n, N, P, σSq`) such
that for every `σSq`-sub-Gaussian distribution `P` (`0 < σSq`), sample size `N ≥ 1`, and
`η ∈ (0, 1]`, the centered empirical second moment concentrates around `S = covMatrix P` with
probability at least `1 - η`. -/
theorem centered_sample_second_moment_concentration :
    ∃ (C₁ C₂ C₃ : ℝ), 0 < C₁ ∧ 1 ≤ C₂ ∧ 0 < C₃ ∧
      ∀ (n N : ℕ) [NeZero N] {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))},
        IsSubGaussianDist σSq P → 0 < σSq →
        ∀ η ∈ Set.Ioc 0 1,
          let μ := ∫ x, x ∂P
          let S := TauCeti.covMatrix P
          (Measure.pi fun _ : Fin N ↦ P).real
            {ω | ‖((N : ℝ)⁻¹ • ∑ k : Fin N,
                Matrix.of fun i j ↦ (ω k - μ) i * (ω k - μ) j) - S‖ ≤
              σSq * C₁ * (Real.sqrt (n / N) + n / N) +
                σSq * (Real.sqrt (Real.log (C₂ / η) / (C₃ * N)) +
                  Real.log (C₂ / η) / (C₃ * N))} ≥ 1 - η :=
  ⟨432 * Real.log 81, 2, (432 ^ 2 : ℝ)⁻¹, by linarith [half_le_log_two_and_one_le_log_81.2],
    by norm_num, by positivity,
    fun _ _ _ _ _ hP hσ _ hη ↦ centered_sample_second_moment_concentration_explicit hP hσ hη⟩

private lemma sample_second_moment_concentration_explicit
    {n N : ℕ} [NeZero N] {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))}
    (hP : IsSubGaussianDist σSq P) (hσ : 0 < σSq) {η : ℝ} (hη : η ∈ Set.Ioc 0 1) :
    (Measure.pi fun _ : Fin N ↦ P).real
      {ω | ‖sampleSecondMomentMat N ω -
          (TauCeti.covMatrix P + Matrix.of fun i j ↦ (∫ x, x ∂P) i * (∫ x, x ∂P) j)‖ ≤
        σSq * (432 * Real.log 81) * (Real.sqrt (n / N) + n / N) +
          σSq * (Real.sqrt (Real.log (4 / η) / ((432 ^ 2 : ℝ)⁻¹ * N)) +
            Real.log (4 / η) / ((432 ^ 2 : ℝ)⁻¹ * N)) +
          2 * ‖∫ x, x ∂P‖ * Real.sqrt σSq * (Real.sqrt (n / N) +
            Real.sqrt (2 * Real.log (4 / η) / N))} ≥ 1 - η := by
  let μ := ∫ x, x ∂P; let S := TauCeti.covMatrix P
  let C₁ : ℝ := 432 * Real.log 81; let C₃ : ℝ := (432 ^ 2 : ℝ)⁻¹
  let PN := Measure.pi fun _ : Fin N ↦ P
  have _ : IsProbabilityMeasure P := hP.mem_M2.1
  have _ : IsProbabilityMeasure PN := inferInstance
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hη2 : η / 2 ∈ Set.Ioc 0 1 := ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hcent := centered_sample_second_moment_concentration_explicit (N := N) hP hσ hη2
  have hmean := unwhitened_sample_mean_concentration (N := N) hP hσ hη2
  rw [show (2 : ℝ) / (η / 2) = 4 / η by ring] at hcent
  let R₁ : ℝ := σSq * C₁ * (Real.sqrt (n / N) + n / N) +
    σSq * (Real.sqrt (Real.log (4 / η) / (C₃ * N)) + Real.log (4 / η) / (C₃ * N))
  let R₂ : ℝ := Real.sqrt σSq * (Real.sqrt (n / N) + Real.sqrt (2 * Real.log (1 / (η / 2)) / N))
  let R : ℝ := R₁ + 2 * ‖μ‖ * Real.sqrt σSq *
    (Real.sqrt (n / N) + Real.sqrt (2 * Real.log (4 / η) / N))
  let A₁ : Set (Fin N → EuclideanSpace ℝ (Fin n)) :=
    {ω | ‖((N : ℝ)⁻¹ • ∑ k : Fin N, Matrix.of fun i j ↦ (ω k - μ) i * (ω k - μ) j) - S‖ ≤ R₁}
  let A₂ : Set (Fin N → EuclideanSpace ℝ (Fin n)) := {ω | ‖sampleMeanVec N ω - μ‖ ≤ R₂}
  have hdecomp : ∀ ω : Fin N → EuclideanSpace ℝ (Fin n),
      sampleSecondMomentMat N ω - (S + Matrix.of fun i j ↦ μ i * μ j) =
        (((N : ℝ)⁻¹ • ∑ k : Fin N, Matrix.of fun i j ↦ (ω k - μ) i * (ω k - μ) j) - S) +
          (Matrix.of fun i j ↦ (sampleMeanVec N ω - μ) i * μ j) +
          (Matrix.of fun i j ↦ μ i * (sampleMeanVec N ω - μ) j) := fun ω ↦ by
    ext i j
    have hsum_i : (∑ k : Fin N, ω k).ofLp i = ∑ k : Fin N, (ω k).ofLp i := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
    have hsum_j : (∑ k : Fin N, ω k).ofLp j = ∑ k : Fin N, (ω k).ofLp j := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [sampleSecondMomentMat_def, sampleMeanVec_def, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, PiLp.sub_apply, PiLp.smul_apply,
      hsum_i, hsum_j, smul_eq_mul]
    have hpt : ∀ k : Fin N, ((ω k).ofLp i - μ.ofLp i) * ((ω k).ofLp j - μ.ofLp j) =
        (ω k).ofLp i * (ω k).ofLp j - (ω k).ofLp i * μ.ofLp j -
          μ.ofLp i * (ω k).ofLp j + μ.ofLp i * μ.ofLp j := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']; ring
  have hsub : A₁ ∩ A₂ ⊆
      {ω | ‖sampleSecondMomentMat N ω - (S + Matrix.of fun i j ↦ μ i * μ j)‖ ≤ R} := by
    rintro ω ⟨hω₁, hω₂⟩; simp only [A₁, A₂, Set.mem_ofPred_eq] at hω₁ hω₂ ⊢
    have hlog_le : Real.log (1 / (η / 2)) ≤ Real.log (4 / η) :=
      Real.log_le_log (div_pos zero_lt_one hη2.1) (by
        rw [show (1 : ℝ) / (η / 2) = 2 / η by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hη.1.le)
    have hR₂_le : R₂ ≤ Real.sqrt σSq *
        (Real.sqrt (n / N) + Real.sqrt (2 * Real.log (4 / η) / N)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (by linarith) hNpos.le)) _) (Real.sqrt_nonneg _)
    rw [hdecomp ω]
    have htri1 := norm_add_le
      ((((N : ℝ)⁻¹ • ∑ k : Fin N, Matrix.of fun i j ↦ (ω k - μ) i * (ω k - μ) j) - S) +
        (Matrix.of fun i j ↦ (sampleMeanVec N ω - μ) i * μ j))
      (Matrix.of fun i j ↦ μ i * (sampleMeanVec N ω - μ) j)
    have htri2 := norm_add_le
      (((N : ℝ)⁻¹ • ∑ k : Fin N, Matrix.of fun i j ↦ (ω k - μ) i * (ω k - μ) j) - S)
      (Matrix.of fun i j ↦ (sampleMeanVec N ω - μ) i * μ j)
    dsimp only [R]
    nlinarith [opNorm_outer_le (sampleMeanVec N ω - μ) μ, opNorm_outer_le μ (sampleMeanVec N ω - μ),
      norm_nonneg μ]
  have hmeas_A₁ : MeasurableSet A₁ := by
    have hm : Measurable (fun ω : Fin N → EuclideanSpace ℝ (Fin n) ↦
        ((N : ℝ)⁻¹ • ∑ k : Fin N, Matrix.of fun i j ↦ (ω k - μ) i * (ω k - μ) j) - S) := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      rw [show (fun ω : Fin N → EuclideanSpace ℝ (Fin n) ↦
          (((N : ℝ)⁻¹ • ∑ k : Fin N,
            Matrix.of fun i' j' : Fin n ↦ (ω k - μ) i' * (ω k - μ) j') - S) i j) =
          fun ω ↦ (N : ℝ)⁻¹ *
            (∑ k : Fin N, ((ω k).ofLp i - μ.ofLp i) * ((ω k).ofLp j - μ.ofLp j)) - S i j by
        ext ω; simp [Matrix.sum_apply]]
      exact (by fun_prop : Continuous _).measurable
    exact measurableSet_le (opNorm_matrix_continuous.measurable.comp hm) measurable_const
  have hmeas_A₂ : MeasurableSet A₂ :=
    measurableSet_le
      (continuous_norm.measurable.comp ((measurable_sampleMeanVec N).sub measurable_const))
      measurable_const
  have hA₁_ge : 1 - η / 2 ≤ PN.real A₁ := hcent
  have hA₂_ge : 1 - η / 2 ≤ PN.real A₂ := hmean
  have hunion : PN.real (A₁ᶜ ∪ A₂ᶜ) ≤ η := by
    have h1c : PN.real A₁ᶜ ≤ η / 2 := by rw [measureReal_compl hmeas_A₁, probReal_univ]; linarith
    have h2c : PN.real A₂ᶜ ≤ η / 2 := by rw [measureReal_compl hmeas_A₂, probReal_univ]; linarith
    linarith [measureReal_union_le (μ := PN) A₁ᶜ A₂ᶜ]
  have hinter : 1 - η ≤ PN.real (A₁ ∩ A₂) := by
    rw [← Set.compl_inter A₁ A₂, measureReal_compl (hmeas_A₁.inter hmeas_A₂), probReal_univ]
      at hunion
    linarith
  exact hinter.trans (measureReal_mono hsub)

/-- **Lemma 6 (`lemma:sample-cov`, repaired) — Concentration inequality for the sample
second-moment matrix**:
there exist universal constants `C₁ > 0`, `C₂ ≥ 1`, `C₃ > 0` such that for every `σSq`-sub-Gaussian
distribution `P` (`0 < σSq`), sample size `N ≥ 1`, and `η ∈ (0, 1]`, `sampleSecondMomentMat N`
concentrates around `M = S + μ μᵀ` with probability at least `1 - η`, reducing exactly to the
paper's `ρ_M(η)` when `μ = 0` and including the `2 ‖μ‖` cross-term bound in general. -/
theorem sample_second_moment_concentration :
    ∃ (C₁ C₂ C₃ : ℝ), 0 < C₁ ∧ 1 ≤ C₂ ∧ 0 < C₃ ∧
      ∀ (n N : ℕ) [NeZero N] {σSq : ℝ} {P : Measure (EuclideanSpace ℝ (Fin n))},
        IsSubGaussianDist σSq P → 0 < σSq →
        ∀ η ∈ Set.Ioc 0 1,
          let μ := ∫ x, x ∂P
          let S := TauCeti.covMatrix P
          (Measure.pi fun _ : Fin N ↦ P).real
            {ω | ‖sampleSecondMomentMat N ω - (S + Matrix.of fun i j ↦ μ i * μ j)‖ ≤
              σSq * C₁ * (Real.sqrt (n / N) + n / N) +
                σSq * (Real.sqrt (Real.log (C₂ / η) / (C₃ * N)) +
                  Real.log (C₂ / η) / (C₃ * N)) +
                2 * ‖μ‖ * Real.sqrt σSq * (Real.sqrt (n / N) +
                  Real.sqrt (2 * Real.log (C₂ / η) / N))} ≥ 1 - η :=
  ⟨432 * Real.log 81, 4, (432 ^ 2 : ℝ)⁻¹, by linarith [half_le_log_two_and_one_le_log_81.2],
    by norm_num, by positivity,
    fun _ _ _ _ _ hP hσ _ hη ↦ sample_second_moment_concentration_explicit hP hσ hη⟩

/-- **Corollary 2 (`corollary:finite-sample:SAA`) — Non-asymptotic Gelbrich guarantee for
empirical estimators**:
given `μ`, `S ≻ 0` (`[NeZero n]`), and `0 < σSq`, there exist constants `c₁ > 0` and `c₂ > 0`
(depending only on `μ, S, σSq, n` and independent of `P`, `N`, and `η`) such that for every
`σSq`-sub-Gaussian distribution `P` with mean `μ` and covariance `S`, every `N ≥ 1` (`[NeZero N]`),
and every `η ∈ (0, 1]`,
`P^N { G((μHat_N, SHat_N), (μ, S)) ≤ (c₁ + c₂ log(1 / η)) / √N } ≥ 1 - η`. -/
theorem empirical_gelbrich_concentration {n : ℕ} [NeZero n]
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {σSq : ℝ} (hσ : 0 < σSq) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {P : Measure (EuclideanSpace ℝ (Fin n))},
        IsSubGaussianDist σSq P → ∫ x, x ∂P = μ → TauCeti.covMatrix P = S →
        ∀ (N : ℕ) [NeZero N] (η : ℝ), η ∈ Set.Ioc 0 1 →
          (Measure.pi fun _ : Fin N ↦ P).real
            {ω | gelbrichDist (sampleMeanVec N ω) μ (sampleCovMat N ω) S ≤
              (c₁ + c₂ * Real.log (1 / η)) / Real.sqrt N} ≥ 1 - η := by
  let lamMin := hS.posSemidef.isHermitian.eigenvalues₀
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlamPos : 0 < lamMin := (frobenius_sqrt_sub_sqrt_le hS.posSemidef hS).1
  have hStr_nn : 0 ≤ S.trace := hS.posSemidef.trace_nonneg
  let C := Real.sqrt (σSq / lamMin)
  let k₁ : ℝ := 1 + 2 * ‖μ‖ / Real.sqrt lamMin
  let k₂ : ℝ := 1 / Real.sqrt lamMin; let k₃ : ℝ := Real.sqrt n / Real.sqrt lamMin
  let C₁ : ℝ := 432 * Real.log 81; let C₃ : ℝ := (432 ^ 2 : ℝ)⁻¹
  have hlog81 : (1 : ℝ) ≤ Real.log 81 := half_le_log_two_and_one_le_log_81.2
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hlog8_nn : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  let aμ : ℝ := C * (Real.sqrt S.trace + Real.sqrt (2 * ‖S‖) * (1 + Real.log 2))
  let bμ : ℝ := C * Real.sqrt (2 * ‖S‖)
  let aμ2 : ℝ := 2 * C ^ 2 * (S.trace + 2 * ‖S‖ * Real.log 2); let bμ2 : ℝ := 4 * C ^ 2 * ‖S‖
  let aM : ℝ := σSq * C₁ * (Real.sqrt n + n) + σSq * (1 + 2 * Real.log 8 / C₃) +
    2 * ‖μ‖ * Real.sqrt σSq * (Real.sqrt n + 1 + 2 * Real.log 8)
  let bM : ℝ := σSq * (2 / C₃) + 4 * ‖μ‖ * Real.sqrt σSq
  let c₁ : ℝ := k₁ * aμ + k₂ * aμ2 + k₃ * aM + 1
  let c₂ : ℝ := k₁ * bμ + k₂ * bμ2 + k₃ * bM + 1
  refine ⟨c₁, c₂, by dsimp [c₁, k₁, k₂, k₃, aμ, aμ2, aM, C, C₁, C₃]; positivity,
    by dsimp [c₂, k₁, k₂, k₃, bμ, bμ2, bM, C, C₃]; positivity,
    fun {P} hP hμ_eq hS_eq N _ η hη ↦ ?_⟩
  have _ : IsProbabilityMeasure P := hP.mem_M2.1
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr NeZero.one_le
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsqrtN_le : Real.sqrt N ≤ N := by
    nlinarith [Real.one_le_sqrt.mpr hN1, Real.mul_self_sqrt hNpos.le]
  have hdivN_le : ∀ {u : ℝ}, 0 ≤ u → u / (N : ℝ) ≤ u / Real.sqrt N := fun hu ↦
    div_le_div_of_nonneg_left hu hsqrtN_pos hsqrtN_le
  have hsqrt_le : ∀ {u : ℝ}, 0 ≤ u → Real.sqrt u ≤ 1 + u := fun hu ↦
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  let ρμ : ℝ → ℝ := fun δ ↦
    C * (Real.sqrt (S.trace / N) + Real.sqrt (2 * ‖S‖ * Real.log (1 / δ) / N))
  let ρM : ℝ → ℝ := fun δ ↦
    σSq * C₁ * (Real.sqrt (n / N) + n / N) +
      σSq * (Real.sqrt (Real.log (4 / δ) / (C₃ * N)) + Real.log (4 / δ) / (C₃ * N)) +
      2 * ‖μ‖ * Real.sqrt σSq * (Real.sqrt (n / N) + Real.sqrt (2 * Real.log (4 / δ) / N))
  have hη2 : η / 2 ∈ Set.Ioc 0 1 := ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hS_P : (TauCeti.covMatrix P).PosDef := hS_eq ▸ hS
  have heig : ∀ {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian), A = S →
      hA.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
        lamMin :=
    fun _ h ↦ by subst h; rfl
  have hprob := (finite_sample_gelbrich μ hS N P (sampleMeanVec N) (sampleSecondMomentMat N)
    (measurable_sampleMeanVec N) (measurable_sampleSecondMomentMat N)
    (fun ω ↦ by simpa only [← sampleCovMat_def] using posSemidef_sampleCovMat N ω) ρμ ρM
    (fun δ hδ ↦ by
      have hm := (sample_mean_concentration_explicit (N := N) hP hσ hS_P).2 δ hδ
      rw [heig _ hS_eq, hμ_eq, hS_eq] at hm
      exact hm)
    (fun δ hδ ↦ by
      have hs := sample_second_moment_concentration_explicit (N := N) hP hσ hδ
      rw [hμ_eq, hS_eq] at hs
      exact hs)).2.2.2
    (η / 2) hη2 (η / 2) hη2
  simp only [← sampleCovMat_def] at hprob
  let L : ℝ := Real.log (1 / η)
  have hL_nn : 0 ≤ L := Real.log_nonneg (one_le_one_div hη.1 hη.2)
  have hlog_η2 : Real.log (1 / (η / 2)) = Real.log 2 + L := by
    dsimp [L]; rw [show 1 / (η / 2) = 2 * (1 / η) by ring,
      Real.log_mul two_ne_zero (one_div_ne_zero hη.1.ne')]
  have hlog_4 : Real.log (4 / (η / 2)) = Real.log 8 + L := by
    dsimp [L]; rw [show 4 / (η / 2) = 8 * (1 / η) by ring,
      Real.log_mul (by norm_num) (one_div_ne_zero hη.1.ne')]
  have hρμ_le : ρμ (η / 2) ≤ (aμ + bμ * L) / Real.sqrt N := by
    dsimp only [ρμ]; rw [hlog_η2, Real.sqrt_div hStr_nn,
      show 2 * ‖S‖ * (Real.log 2 + L) / N = (2 * ‖S‖) * (Real.log 2 + L) / N by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have hnum : C * (Real.sqrt S.trace + Real.sqrt (2 * ‖S‖) * Real.sqrt (Real.log 2 + L)) ≤
        aμ + bμ * L := by
      dsimp only [aμ, bμ]; have : 0 ≤ C * Real.sqrt (2 * ‖S‖) := by dsimp [C]; positivity
      nlinarith [hsqrt_le (add_nonneg hlog2_nn hL_nn)]
    calc C * (Real.sqrt S.trace / Real.sqrt N +
          Real.sqrt (2 * ‖S‖) * Real.sqrt (Real.log 2 + L) / Real.sqrt N)
        = (C * (Real.sqrt S.trace + Real.sqrt (2 * ‖S‖) * Real.sqrt (Real.log 2 + L))) /
            Real.sqrt N := by ring
      _ ≤ (aμ + bμ * L) / Real.sqrt N := div_le_div_of_nonneg_right hnum hsqrtN_pos.le
  have hρμ2_le : ρμ (η / 2) ^ 2 ≤ (aμ2 + bμ2 * L) / Real.sqrt N := by
    have hstep1 : ρμ (η / 2) ^ 2 ≤ (2 * C ^ 2 * (S.trace + 2 * ‖S‖ * (Real.log 2 + L))) / N := by
      dsimp only [ρμ]; rw [hlog_η2, mul_pow]
      have h2 : (Real.sqrt (S.trace / N) + Real.sqrt (2 * ‖S‖ * (Real.log 2 + L) / N)) ^ 2 ≤
          2 * (S.trace / N) + 2 * (2 * ‖S‖ * (Real.log 2 + L) / N) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ S.trace / N by positivity),
          Real.sq_sqrt (show 0 ≤ 2 * ‖S‖ * (Real.log 2 + L) / N by positivity),
          sq_nonneg (Real.sqrt (S.trace / N) - Real.sqrt (2 * ‖S‖ * (Real.log 2 + L) / N))]
      exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg C)).trans_eq (by ring)
    exact hstep1.trans ((hdivN_le (by positivity)).trans_eq (by dsimp only [aμ2, bμ2]; ring))
  have hρM_le : ρM (η / 2) ≤ (aM + bM * L) / Real.sqrt N := by
    dsimp only [ρM]; rw [hlog_4]
    have ht1 : Real.sqrt (n / N) + (n : ℝ) / N ≤ (Real.sqrt n + n) / Real.sqrt N := by
      rw [Real.sqrt_div (Nat.cast_nonneg n)]
      linarith [hdivN_le (Nat.cast_nonneg n), add_div (Real.sqrt n) (n : ℝ) (Real.sqrt N)]
    have ht2 : Real.sqrt ((Real.log 8 + L) / (C₃ * N)) ≤
        (1 + (Real.log 8 + L) / C₃) / Real.sqrt N := by
      rw [show (Real.log 8 + L) / (C₃ * N) = ((Real.log 8 + L) / C₃) / N by ring,
        Real.sqrt_div (by dsimp [C₃]; positivity)]
      exact div_le_div_of_nonneg_right (hsqrt_le (by dsimp [C₃]; positivity)) hsqrtN_pos.le
    have ht3 : (Real.log 8 + L) / (C₃ * N) ≤ ((Real.log 8 + L) / C₃) / Real.sqrt N := by
      rw [show (Real.log 8 + L) / (C₃ * N) = ((Real.log 8 + L) / C₃) / N by ring]
      exact hdivN_le (by dsimp [C₃]; positivity)
    have ht4 : Real.sqrt (2 * (Real.log 8 + L) / N) ≤
        (1 + 2 * (Real.log 8 + L)) / Real.sqrt N := by
      rw [Real.sqrt_div (by positivity)]
      exact div_le_div_of_nonneg_right (hsqrt_le (by positivity)) hsqrtN_pos.le
    have ht5 : Real.sqrt (n / N) + Real.sqrt (2 * (Real.log 8 + L) / N) ≤
        (Real.sqrt n + 1 + 2 * (Real.log 8 + L)) / Real.sqrt N := by
      calc Real.sqrt (n / N) + Real.sqrt (2 * (Real.log 8 + L) / N)
          = Real.sqrt n / Real.sqrt N + Real.sqrt (2 * (Real.log 8 + L) / N) := by
            rw [Real.sqrt_div (Nat.cast_nonneg n)]
        _ ≤ Real.sqrt n / Real.sqrt N + (1 + 2 * (Real.log 8 + L)) / Real.sqrt N :=
            add_le_add le_rfl ht4
        _ = (Real.sqrt n + 1 + 2 * (Real.log 8 + L)) / Real.sqrt N := by ring
    have hmul1 := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ σSq * C₁ by dsimp [C₁]; positivity)
    have hmul2 := mul_le_mul_of_nonneg_left (add_le_add ht2 ht3) hσ.le
    have hmul3 := mul_le_mul_of_nonneg_left ht5 (show 0 ≤ 2 * ‖μ‖ * Real.sqrt σSq by positivity)
    exact (add_le_add (add_le_add hmul1 hmul2) hmul3).trans_eq (by dsimp only [aM, bM]; ring)
  have hk₁ : 0 ≤ k₁ := by dsimp [k₁]; positivity
  have hk₂ : 0 ≤ k₂ := by dsimp [k₂]; positivity
  have hk₃ : 0 ≤ k₃ := by dsimp [k₃]; positivity
  have hrad_tot : k₁ * ρμ (η / 2) + k₂ * ρμ (η / 2) ^ 2 + k₃ * ρM (η / 2) ≤
      (c₁ + c₂ * L) / Real.sqrt N := by
    have hsum_le := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hρμ_le hk₁)
      (mul_le_mul_of_nonneg_left hρμ2_le hk₂)) (mul_le_mul_of_nonneg_left hρM_le hk₃)
    have hextra : 0 ≤ (1 + L) / Real.sqrt N := by positivity
    have hid : k₁ * ((aμ + bμ * L) / Real.sqrt N) + k₂ * ((aμ2 + bμ2 * L) / Real.sqrt N) +
        k₃ * ((aM + bM * L) / Real.sqrt N) + (1 + L) / Real.sqrt N =
        (c₁ + c₂ * L) / Real.sqrt N := by dsimp only [c₁, c₂]; ring
    linarith
  rw [show 1 - η / 2 - η / 2 = 1 - η by ring] at hprob
  exact hprob.trans (measureReal_mono fun _ hω ↦ le_trans hω hrad_tot)

end SampleSecondMomentAndSAA

end Papers.arxiv_2112_09959

end
