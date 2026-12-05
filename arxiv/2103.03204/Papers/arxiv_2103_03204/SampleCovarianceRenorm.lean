module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proof translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.SampleCovarianceTheorem

/-!
# Positive-Trace Renormalization for Sample-Covariance Ensembles (`arXiv:2103.03204v1`)

This module formalizes `Remark 1.3` (`tendstoWeaklyInProb_weightedRankOneSum_renorm`):
when `sup_α |tr Q_{n,α} - a| → 0` and `√(n + 1) ‖Q_{(n)} - (a / (n + 1)) I_{n+1}‖_{HS} → 0`
for `a > 0`, rescaling `y'_{n,α} = a⁻¹ᐟ² y_{n,α}` and `ξ'_{n,α} = a ξ_{n,α}` yields weak
convergence in probability to the renormalized Pastur–Stieltjes law `μ_a`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`): `Remark 1.3`.

## Formalization notes

None.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204

section Renormalization

/-- **Remark 1.3**: positive-trace renormalization for `a > 0`. When
`sup_α |tr Q_{n,α} - a| → 0` and `√(n + 1) ‖Q_{(n)} - (a / (n + 1)) I_{n+1}‖_{HS} → 0`,
rescaling `y'_{n,α} = a⁻¹ᐟ² y_{n,α}` and `ξ'_{n,α} = a ξ_{n,α}` yields weak convergence in
probability to the law `μ_a` whose Stieltjes transform solves
`z f = -1 + a f ∫ (1 + a ξ f)⁻¹ dws(ξ)`. -/
theorem tendstoWeaklyInProb_weightedRankOneSum_renorm
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {ξ₀ : ∀ n, Ω n → ℝ} {ws : SignedMeasure ℝ}
    {y : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ}
    {a : ℝ} (ha : 0 < a)
    (hy : HasQuadraticFormConcentration P (fun n ↦ n + 1) m y)
    (hξ : HasSignedWeightLimit P m ξ ξ₀ ws)
    (hξy : ∀ n, IndepFun (fun ω α ↦ ξ n α ω) (fun ω α ↦ y n α ω) (P n))
    (hop : ∃ C_op : ℝ, ∀ n (α : Fin (m n)),
      ‖secondMomentMatrix (P n) (y n α)‖ ≤ C_op / (n + 1 : ℝ))
    (htr : Tendsto (fun n ↦ ⨆ α : Fin (m n),
      |(secondMomentMatrix (P n) (y n α)).trace - a|) atTop (𝓝 0))
    (havg : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ) *
      (((m n : ℝ)⁻¹ • ∑ α : Fin (m n), secondMomentMatrix (P n) (y n α)) -
        ((a / (n + 1 : ℝ)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).matrixFrobNorm)
      atTop (𝓝 0)) :
    let ws_a : SignedMeasure ℝ :=
      a • ((ws.toJordanDecomposition.posPart.map (fun x : ℝ ↦ a * x)).toSignedMeasure -
        (ws.toJordanDecomposition.negPart.map (fun x : ℝ ↦ a * x)).toSignedMeasure)
    let μ_a := weightedSampleStieltjesMeasure (ws_a Set.univ)
      (ws_a.totalVariation.withDensity (fun x ↦ ENNReal.ofReal |x|))
    TendstoWeaklyInProb P
      (fun n ω ↦ (weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω)).spectralMeasure
        (isHermitian_weightedRankOneSum _ _))
      ⟨μ_a, inferInstance⟩ ∧
    (∀ z : ℂ, z.im ≠ 0 →
      z * resolventTransform μ_a z = -1 + (a : ℂ) * resolventTransform μ_a z *
        SignedMeasure.complexIntegral ws
          (fun x ↦ (1 + (a : ℂ) * (x : ℂ) * resolventTransform μ_a z)⁻¹)) := by
  intro ws_a μ_a
  let ξ' : ∀ n, Fin (m n) → Ω n → ℝ := fun n α ω ↦ a * ξ n α ω
  let ξ₀' : ∀ n, Ω n → ℝ := fun n ω ↦ a * ξ₀ n ω
  let y' : ∀ n, Fin (m n) → Ω n → Fin (n + 1) → ℝ := fun n α ω i ↦ (Real.sqrt a)⁻¹ * y n α ω i
  have ha_ne : a ≠ 0 := ha.ne'
  have hsq_inv : (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ = a⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt ha.le]
  have hsum_eq (n : ℕ) (ω : Ω n) :
      weightedRankOneSum (fun α ↦ ξ' n α ω) (fun α ↦ y' n α ω) =
        weightedRankOneSum (fun α ↦ ξ n α ω) (fun α ↦ y n α ω) := by
    ext i j; simp only [weightedRankOneSum_apply, ξ', y']
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have h1 :
        a * ξ n α ω * ((Real.sqrt a)⁻¹ * y n α ω i * ((Real.sqrt a)⁻¹ * y n α ω j)) =
          (a * ((Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹)) *
            (ξ n α ω * (y n α ω i * y n α ω j)) := by ring
    rw [h1, hsq_inv, mul_inv_cancel₀ ha_ne, one_mul]
  obtain ⟨hiy, hy4, hvar_y⟩ := (hasQuadraticFormConcentration_def P (fun n ↦ n + 1) m y).mp hy
  obtain ⟨hiξ, hident, hLp4, hw_lim, M, hmom⟩ := (hasSignedWeightLimit_def P m ξ ξ₀ ws).mp hξ
  have hQ_eq (n : ℕ) (α : Fin (m n)) :
      secondMomentMatrix (P n) (y' n α) = a⁻¹ • secondMomentMatrix (P n) (y n α) := by
    ext i j; simp only [secondMomentMatrix_apply, Matrix.smul_apply, smul_eq_mul, y']
    simp_rw [show ∀ ω, (Real.sqrt a)⁻¹ * y n α ω i * ((Real.sqrt a)⁻¹ * y n α ω j) =
      a⁻¹ * (y n α ω i * y n α ω j) from fun ω ↦ by rw [← hsq_inv]; ring, integral_const_mul]
  let μP := ws.toJordanDecomposition.posPart
  let μN := ws.toJordanDecomposition.negPart
  let μPa := μP.map (fun x : ℝ ↦ a * x)
  let μNa := μN.map (fun x : ℝ ↦ a * x)
  have hsing_a : (Real.toNNReal a • μPa) ⟂ₘ (Real.toNNReal a • μNa) := by
    obtain ⟨S, hS, _, _, hP_S, hM_Sc⟩ := ws.toJordanDecomposition.exists_compl_positive_negative
    let S' : Set ℝ := (fun x : ℝ ↦ a⁻¹ * x) ⁻¹' S
    have hS' : MeasurableSet S' := (measurable_const_mul a⁻¹) hS
    refine ⟨S', hS', ?_, ?_⟩
    · simp only [smul_apply, μPa, Measure.map_apply (measurable_const_mul a) hS']
      rw [show (fun x : ℝ ↦ a * x) ⁻¹' S' = S by
        ext x; simp [S', ← mul_assoc, inv_mul_cancel₀ ha_ne], hP_S, smul_zero]
    · simp only [smul_apply, μNa, Measure.map_apply (measurable_const_mul a) hS'.compl]
      rw [show (fun x : ℝ ↦ a * x) ⁻¹' S'ᶜ = Sᶜ by
        ext x; simp [S', ← mul_assoc, inv_mul_cancel₀ ha_ne], hM_Sc, smul_zero]
  have hjor_a : ws_a.toJordanDecomposition =
      ⟨Real.toNNReal a • μPa, Real.toNNReal a • μNa, hsing_a⟩ := by
    have hm_mul : Measurable (fun x : ℝ ↦ a * x) := measurable_const_mul a
    have : IsFiniteMeasure μPa := ⟨by
      dsimp only [μPa]; rw [Measure.map_apply hm_mul MeasurableSet.univ]
      exact measure_lt_top μP _⟩
    have : IsFiniteMeasure μNa := ⟨by
      dsimp only [μNa]; rw [Measure.map_apply hm_mul MeasurableSet.univ]
      exact measure_lt_top μN _⟩
    apply SignedMeasure.toJordanDecomposition_eq
    ext E hE
    simp only [ws_a, JordanDecomposition.toSignedMeasure, smul_apply, sub_apply,
      Measure.toSignedMeasure_apply_measurable hE, smul_eq_mul, measureReal_def,
      ENNReal.toReal_smul, NNReal.smul_def, Real.coe_toNNReal a ha.le]
    dsimp only [μPa, μNa, μP, μN]; ring
  have hy' : HasQuadraticFormConcentration P (fun n ↦ n + 1) m y' := by
    rw [hasQuadraticFormConcentration_def]
    refine ⟨(hiy · |>.comp (fun _ u i ↦ (Real.sqrt a)⁻¹ * u i) fun _ ↦ by fun_prop),
      fun n α ↦ ((hy4 n α).const_smul (Real.sqrt a)⁻¹).ae_eq (.of_forall fun ω ↦ by ext i; rfl),
      fun ε hε ↦ ?_⟩
    filter_upwards [hvar_y (ε * a ^ 2) (by positivity)] with n hn α D hD
    have hq_sc : (fun ω ↦ y' n α ω ⬝ᵥ (D *ᵥ y' n α ω)) =
        fun ω ↦ a⁻¹ * (y n α ω ⬝ᵥ (D *ᵥ y n α ω)) := by
      ext ω; simp only [y', dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (Real.sqrt a)⁻¹ * y n α ω i * (D i j * ((Real.sqrt a)⁻¹ * y n α ω j)) =
        ((Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹) * (y n α ω i * (D i j * y n α ω j)) by ring, hsq_inv]
    rw [hq_sc, variance_const_mul]
    have hlt := hn α D hD; rw [inv_pow, inv_mul_lt_iff₀ (sq_pos_of_pos ha)]; linarith
  have hξ' : HasSignedWeightLimit P m ξ' ξ₀' ws_a := by
    rw [hasSignedWeightLimit_def]
    refine ⟨fun n ↦ (hiξ n).comp (fun _ x ↦ a * x) fun _ ↦ measurable_const_mul a,
      fun n α ↦ (hident n α).comp (measurable_const_mul a),
      fun n ↦ (hLp4 n).const_mul a, ?_, ⟨(max a 1) ^ 4 * max M 0, fun n p hp ↦ ?_⟩⟩
    · rw [tendstoSignedMeasureWeakly_def]; intro φ
      let φ_a : BoundedContinuousFunction ℝ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ φ (a * x))
          (φ.continuous.comp (continuous_const_mul a)) ‖φ‖ fun x ↦ φ.norm_coe_le_norm (a * x)
      have hlhs (n : ℕ) :
          SignedMeasure.realIntegral
              (tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (ξ₀' n)) φ =
            a * SignedMeasure.realIntegral
              (tiltedWeightSignedMeasure ((m n : ℝ) / (n + 1 : ℝ)) (P n) (ξ₀ n)) φ_a := by
        rw [realIntegral_tiltedWeightSignedMeasure (by positivity)
            ((hLp4 n).const_mul a |>.mono_exponent (by norm_num)),
          realIntegral_tiltedWeightSignedMeasure (by positivity)
            ((hLp4 n).mono_exponent (by norm_num))]
        simp only [φ_a, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        rw [show (fun ω ↦ φ (a * ξ₀ n ω) * (a * ξ₀ n ω)) =
            fun ω ↦ a * (φ (a * ξ₀ n ω) * ξ₀ n ω) from funext fun _ ↦ by ring,
          integral_const_mul]
        ring
      have hrhs : SignedMeasure.realIntegral ws_a φ = a * SignedMeasure.realIntegral ws φ_a := by
        rw [SignedMeasure.realIntegral_def, hjor_a, integral_smul_nnreal_measure,
          integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
          Real.coe_toNNReal a ha.le, smul_eq_mul, smul_eq_mul,
          integral_map (measurable_const_mul a).aemeasurable φ.continuous.aestronglyMeasurable,
          integral_map (measurable_const_mul a).aemeasurable φ.continuous.aestronglyMeasurable,
          SignedMeasure.realIntegral_def]
        dsimp only [μP, μN, φ_a, BoundedContinuousFunction.coe_ofNormedAddCommGroup]; ring
      simp_rw [hlhs, hrhs]
      exact (tendsto_const_nhds (x := a)).mul
        ((tendstoSignedMeasureWeakly_def _ ws).mp hw_lim φ_a)
    · have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 := by simpa using hp
      have hp4 : p + 1 ≤ 4 := by rcases hp_cases with rfl | rfl | rfl <;> norm_num
      simp_rw [ξ₀', abs_mul, abs_of_pos ha, mul_pow, integral_const_mul]
      have ha_pow : a ^ (p + 1) ≤ (max a 1) ^ 4 :=
        (pow_le_pow_left₀ ha.le (le_max_left a 1) (p + 1)).trans
          (pow_le_pow_right₀ (le_max_right a 1) hp4)
      have h1 := mul_le_mul ha_pow ((hmom n p hp).trans (le_max_left M 0))
        (by positivity) (by positivity)
      linarith [show ((m n : ℝ) / (n + 1 : ℝ)) * (a ^ (p + 1) * ∫ ω, |ξ₀ n ω| ^ (p + 1) ∂(P n)) =
        a ^ (p + 1) * (((m n : ℝ) / (n + 1 : ℝ)) * ∫ ω, |ξ₀ n ω| ^ (p + 1) ∂(P n)) by ring]
  have hξy' : ∀ n, IndepFun (fun ω α ↦ ξ' n α ω) (fun ω α ↦ y' n α ω) (P n) := fun n ↦
    (hξy n).comp (φ := fun u : Fin (m n) → ℝ ↦ fun α ↦ a * u α)
      (ψ := fun v : Fin (m n) → (Fin (n + 1) → ℝ) ↦ fun α i ↦ (Real.sqrt a)⁻¹ * v α i)
      (by fun_prop) (by fun_prop)
  obtain ⟨C_op, hCop⟩ := hop
  have hop' : ∃ C_op' : ℝ, ∀ n (α : Fin (m n)),
      ‖secondMomentMatrix (P n) (y' n α)‖ ≤ C_op' / (n + 1 : ℝ) := by
    refine ⟨a⁻¹ * max C_op 0, fun n α ↦ ?_⟩
    rw [hQ_eq n α, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    have h1 := (hCop n α).trans (div_le_div_of_nonneg_right (le_max_left C_op 0) (by positivity))
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)).trans_eq (by ring)
  have htr' : Tendsto (fun n ↦ ⨆ α : Fin (m n),
      |(secondMomentMatrix (P n) (y' n α)).trace - 1|) atTop (𝓝 0) := by
    have heq (n : ℕ) : (⨆ α : Fin (m n), |(secondMomentMatrix (P n) (y' n α)).trace - 1|) =
        a⁻¹ * (⨆ α : Fin (m n), |(secondMomentMatrix (P n) (y n α)).trace - a|) := by
      by_cases hm : Nonempty (Fin (m n))
      · rw [Real.mul_iSup_of_nonneg (inv_nonneg.mpr ha.le)]
        refine iSup_congr fun α ↦ ?_
        rw [hQ_eq n α, Matrix.trace_smul, smul_eq_mul,
          show a⁻¹ * (secondMomentMatrix (P n) (y n α)).trace - 1 =
            a⁻¹ * ((secondMomentMatrix (P n) (y n α)).trace - a) by field_simp [ha_ne],
          abs_mul, abs_of_pos (inv_pos.mpr ha)]
      · have : IsEmpty (Fin (m n)) := not_nonempty_iff.mp hm; simp
    simp_rw [heq]; simpa using (tendsto_const_nhds (x := a⁻¹)).mul htr
  have havg' : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ) *
      (((m n : ℝ)⁻¹ • ∑ α : Fin (m n), secondMomentMatrix (P n) (y' n α)) -
        ((n + 1 : ℝ)⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).matrixFrobNorm)
      atTop (𝓝 0) := by
    have heq (n : ℕ) :
        Real.sqrt (n + 1 : ℝ) *
          (((m n : ℝ)⁻¹ • ∑ α : Fin (m n), secondMomentMatrix (P n) (y' n α)) -
            ((n + 1 : ℝ)⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).matrixFrobNorm =
        a⁻¹ * (Real.sqrt (n + 1 : ℝ) *
          (((m n : ℝ)⁻¹ • ∑ α : Fin (m n), secondMomentMatrix (P n) (y n α)) -
            ((a / (n + 1 : ℝ)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).matrixFrobNorm) := by
      have hmat :
          ((m n : ℝ)⁻¹ • ∑ α : Fin (m n), secondMomentMatrix (P n) (y' n α)) -
            ((n + 1 : ℝ)⁻¹ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
          a⁻¹ • (((m n : ℝ)⁻¹ • ∑ α : Fin (m n), secondMomentMatrix (P n) (y n α)) -
            ((a / (n + 1 : ℝ)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))) := by
        simp_rw [hQ_eq, ← Finset.smul_sum, smul_sub, smul_smul]
        congr 2; · ring
        · field_simp [ha_ne]
      rw [hmat, Matrix.matrixFrobNorm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]; ring
    simp_rw [heq]; simpa using (tendsto_const_nhds (x := a⁻¹)).mul havg
  obtain ⟨hweak, hst⟩ := tendstoWeaklyInProb_weightedRankOneSum hy' hξ' hξy' hop' htr' havg'
  refine ⟨by simpa only [tendstoWeaklyInProb_def, hsum_eq] using hweak, fun z hz ↦ ?_⟩
  have hstz := hst z hz
  have hci : SignedMeasure.complexIntegral ws_a
      (fun x ↦ (1 + (x : ℂ) * resolventTransform μ_a z)⁻¹) =
      (a : ℂ) * SignedMeasure.complexIntegral ws
        (fun x ↦ (1 + (a : ℂ) * (x : ℂ) * resolventTransform μ_a z)⁻¹) := by
    let g : ℝ → ℂ := fun x ↦ (1 + (x : ℂ) * resolventTransform μ_a z)⁻¹
    have hg_cont : Continuous g :=
      Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun x ↦ one_add_mul_resolventTransform_ne_zero μ_a x hz
    rw [SignedMeasure.complexIntegral_def, hjor_a, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
      Real.coe_toNNReal a ha.le, Complex.real_smul, Complex.real_smul,
      integral_map (measurable_const_mul a).aemeasurable hg_cont.aestronglyMeasurable,
      integral_map (measurable_const_mul a).aemeasurable hg_cont.aestronglyMeasurable,
      SignedMeasure.complexIntegral_def]
    dsimp only [μP, μN, g]; push_cast; simp_rw [mul_assoc]; ring
  rw [hci] at hstz; linear_combination hstz

end Renormalization

end Papers.arxiv_2103_03204
