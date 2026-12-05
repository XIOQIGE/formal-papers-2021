module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.Spectral.PositiveSpectralGap
public import PaperLib.Statistics.TimeSeries.MApproximability
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Papers.arxiv_2105_01412.Model

/-!
# Functional Principal Components Regression Operator Estimator

Formalizes the Section 3 operator estimator definitions, structural properties, `HilbertSetting`,
and the integral-kernel remark of Hörmann, Kuenzer, and Rice (arXiv:2105.01412v1, L394–446,
L473–489, L1091–1099):
* Empirical covariance operators `hatCovX`, `hatCovYX`, and `hatCovEpsX`.
* Ordered positive spectral decomposition `hatSpecDecomp`, data-driven truncation rule
  `truncationParam` (`e:chooseTn`), PVE truncation rule `pveTruncation`, finite-rank spectral
  projection `hatProj`, truncated pseudo-inverse `hatCovXInvTrunc`, and FPCA estimator `hatRho`
  (`e:rhohat`).
* Algebraic decomposition identities (`e:varrhodecomp`) and operator norm bounds.
* Assumption `a:hilbertsetting` (`HilbertSetting`) with law and fourth-moment transfer lemmas.
* Integral-kernel operator remark (`L473–489`) with the `≤` Hölder repair.
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

public section

section EmpiricalOperators

variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- Empirical covariance operator of covariates `X`:
`hatCovX X n ω = n⁻¹ • ∑ k ∈ Finset.range n, X_k(ω) ⊗ X_k(ω)`. -/
noncomputable def hatCovX (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) : H₁ →L[ℝ] H₁ :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
    InnerProductSpace.rankOne ℝ (X (k : ℤ) ω) (X (k : ℤ) ω)

theorem hatCovX_def (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    hatCovX X n ω = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      InnerProductSpace.rankOne ℝ (X (k : ℤ) ω) (X (k : ℤ) ω) := by rfl

@[simp]
theorem hatCovX_apply (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) (x : H₁) :
    hatCovX X n ω x = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ⟪X (k : ℤ) ω, x⟫_ℝ • X (k : ℤ) ω := by
  simp [hatCovX_def, InnerProductSpace.rankOne_apply]

@[simp]
theorem hatCovX_zero (X : ℤ → Ω → H₁) (ω : Ω) : hatCovX X 0 ω = 0 := by simp [hatCovX_def]

theorem isSymmetric_hatCovX (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    (hatCovX X n ω : H₁ →ₗ[ℝ] H₁).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, hatCovX_apply, inner_smul_left, inner_smul_right,
    sum_inner, inner_sum, Finset.mul_sum, RCLike.conj_to_real]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm u, mul_comm (⟪_, v⟫_ℝ)]

theorem isSelfAdjoint_hatCovX [CompleteSpace H₁] (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    IsSelfAdjoint (hatCovX X n ω) :=
  (isSymmetric_hatCovX X n ω).isSelfAdjoint

theorem isPositive_hatCovX (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) : (hatCovX X n ω).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨isSymmetric_hatCovX X n ω, fun x ↦ ?_⟩
  simp only [hatCovX_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _)

theorem nuclearENorm_hatCovX_lt_top [CompleteSpace H₁] (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    (hatCovX X n ω).nuclearENorm < ∞ := by
  rw [hatCovX_def, ContinuousLinearMap.nuclearENorm_smul]
  refine ENNReal.mul_lt_top eNorm_lt_top ((ContinuousLinearMap.nuclearENorm_sum_le _ _).trans_lt
    (ENNReal.sum_lt_top.mpr fun k _ ↦ ?_))
  rw [ContinuousLinearMap.nuclearENorm_rankOne]
  exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top

theorem isCompactOperator_hatCovX [CompleteSpace H₁] (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    IsCompactOperator (hatCovX X n ω) :=
  ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top
    (nuclearENorm_hatCovX_lt_top X n ω).ne

theorem hatCovX_mem_traceClass [CompleteSpace H₁] (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    hatCovX X n ω ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H₁ H₁).finiteSubmodule := by
  simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] using nuclearENorm_hatCovX_lt_top X n ω

/-- Empirical covariance operator `hatCovX` bundled in the Hilbert–Schmidt Banach carrier. -/
noncomputable def hatCovXHS [CompleteSpace H₁] (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H₁ H₁).Carrier :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ProbabilityTheory.rankOneHS (X (k : ℤ) ω) (X (k : ℤ) ω)

@[simp]
theorem toContinuousLinearMap_hatCovXHS [CompleteSpace H₁] (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    (hatCovXHS X n ω).toContinuousLinearMap = hatCovX X n ω := by
  rw [hatCovXHS, hatCovX_def, ← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    ProbabilityTheory.toContinuousLinearMap_rankOneHS]

theorem isHilbertSchmidt_hatCovX [CompleteSpace H₁] (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    (hatCovX X n ω).IsHilbertSchmidt := by
  rw [← toContinuousLinearMap_hatCovXHS X n ω]
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H₁
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ← TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b]
  exact (hatCovXHS X n ω).mem_finiteSubmodule

/-- Empirical cross-covariance operator `n⁻¹ • ∑ k ∈ range n, Y_k ⊗ X_k : H₁ →L[ℝ] H₂`. -/
noncomputable def hatCovYX (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (n : ℕ) (ω : Ω) : H₁ →L[ℝ] H₂ :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, InnerProductSpace.rankOne ℝ (Y (k : ℤ) ω) (X (k : ℤ) ω)

theorem hatCovYX_def (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (n : ℕ) (ω : Ω) :
    hatCovYX X Y n ω = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      InnerProductSpace.rankOne ℝ (Y (k : ℤ) ω) (X (k : ℤ) ω) := by rfl

@[simp]
theorem hatCovYX_apply (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (n : ℕ) (ω : Ω) (x : H₁) :
    hatCovYX X Y n ω x =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ⟪X (k : ℤ) ω, x⟫_ℝ • Y (k : ℤ) ω := by
  simp [hatCovYX_def, InnerProductSpace.rankOne_apply]

@[simp] theorem hatCovYX_zero (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (ω : Ω) :
    hatCovYX X Y 0 ω = 0 := by simp [hatCovYX_def]

/-- Empirical error-covariate cross-covariance `Ĉ_{εX} = n⁻¹ ∑_{k<n} ε_k ⊗ X_k`. -/
noncomputable def hatCovEpsX (ε : ℤ → Ω → H₂) (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) : H₁ →L[ℝ] H₂ :=
  hatCovYX X ε n ω

theorem hatCovEpsX_def (ε : ℤ → Ω → H₂) (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    hatCovEpsX ε X n ω = hatCovYX X ε n ω := by rfl

@[simp] theorem hatCovEpsX_apply (ε : ℤ → Ω → H₂) (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) (x : H₁) :
    hatCovEpsX ε X n ω x =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ⟪X (k : ℤ) ω, x⟫_ℝ • ε (k : ℤ) ω :=
  hatCovYX_apply X ε n ω x

@[simp] theorem hatCovEpsX_zero (ε : ℤ → Ω → H₂) (X : ℤ → Ω → H₁) (ω : Ω) :
    hatCovEpsX ε X 0 ω = 0 := hatCovYX_zero X ε ω

theorem hatCovYX_regressionModel
    [MeasurableSpace H₁] [BorelSpace H₁] [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω} (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    {ρOp : H₁ →L[ℝ] H₂} (hρ : M.ρ = ρOp) (n : ℕ) (ω : Ω) :
    hatCovYX M.X M.Y n ω = ρOp ∘L hatCovX M.X n ω + hatCovEpsX M.ε M.X n ω := by
  ext x
  simp only [hatCovYX_apply, add_apply, ContinuousLinearMap.comp_apply, hatCovX_apply,
    hatCovEpsX_apply, M.Y_apply, hρ, map_smul, map_sum, smul_add, Finset.sum_add_distrib]

theorem isHilbertSchmidt_rankOne {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v : F) (u : E) : (InnerProductSpace.rankOne ℝ v u).IsHilbertSchmidt := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ E
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hterm : ∀ i : ι, ‖InnerProductSpace.rankOne ℝ v u (b i)‖ₑ ^ 2 =
      ‖v‖ₑ ^ 2 * ‖⟪b i, u⟫_ℝ‖ₑ ^ 2 := fun i ↦ by
    rw [InnerProductSpace.rankOne_apply, real_inner_comm u (b i), eNorm_smul, mul_pow, mul_comm]
  simp_rw [hterm, ENNReal.tsum_mul_left, b.tsum_enorm_sq_inner u]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (ENNReal.pow_ne_top eNorm_ne_top)

theorem isHilbertSchmidt_hatCovEpsX [CompleteSpace H₁]
    {H₂' : Type*} [NormedAddCommGroup H₂'] [InnerProductSpace ℝ H₂']
    (ε : ℤ → Ω → H₂') (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    (hatCovEpsX ε X n ω).IsHilbertSchmidt := by
  rw [hatCovEpsX_def, hatCovYX_def]
  exact (ContinuousLinearMap.IsHilbertSchmidt.finset_sum (s := Finset.range n) fun k _ ↦
    isHilbertSchmidt_rankOne (ε (k : ℤ) ω) (X (k : ℤ) ω)).smul (n : ℝ)⁻¹

end EmpiricalOperators

section SpectralTruncationAndEstimator

variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- Chosen ordered decreasing positive spectral decomposition of `hatCovX X n ω`. -/
noncomputable def hatSpecDecomp (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    ContinuousLinearMap.PositiveSpectralDecomposition (hatCovX X n ω) :=
  (ContinuousLinearMap.exists_positiveSpectralDecomposition
    (isCompactOperator_hatCovX X n ω) (isPositive_hatCovX X n ω)).some

theorem hatSpecDecomp_eigval_eq_posEigval (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) (k : ℕ) :
    (hatSpecDecomp X n ω).eigval k = (hatCovX X n ω).posEigval k :=
  (ContinuousLinearMap.posEigval_eq_eigval
    (isCompactOperator_hatCovX X n ω) (isPositive_hatCovX X n ω) (hatSpecDecomp X n ω) k).symm

theorem eigval_hatSpecDecomp_eq_zero_of_ge (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω)
    {k : ℕ} (hk : n ≤ k) : (hatSpecDecomp X n ω).eigval k = 0 := by
  classical
  let d := hatSpecDecomp X n ω
  change d.eigval k = 0
  by_contra hne
  have hpos : 0 < d.eigval k := lt_of_le_of_ne (d.eigval_nonneg k) (Ne.symm hne)
  let S_fin : Finset H₁ := (Finset.range n).image (fun j : ℕ ↦ X (j : ℤ) ω)
  let U : Submodule ℝ H₁ := Submodule.span ℝ (S_fin : Set H₁)
  have : Module.Finite ℝ U := Module.Finite.span_of_finite ℝ S_fin.finite_toSet
  have hU_fin : Module.finrank ℝ U ≤ n := (finrank_span_le_card (S_fin : Set H₁)).trans
    (by simp only [Finset.toFinset_coe, S_fin]; exact Finset.card_image_le.trans (by simp))
  let v : Fin (n + 1) → H₁ := fun i ↦ d.eigvec i.1
  have hv_pos : ∀ i : Fin (n + 1), 0 < d.eigval i.1 := fun i ↦
    hpos.trans_le (d.antitone_eigval (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hk))
  have hv_ortho : Orthonormal ℝ v :=
    ⟨fun i ↦ d.eigvec_norm i.1 ((d.eigval_pos_iff i.1).mp (hv_pos i)),
      fun _ _ hji ↦ d.eigvec_ortho (Fin.val_ne_of_ne hji)⟩
  have hv_mem : ∀ i : Fin (n + 1), v i ∈ U := fun i ↦ by
    have hcov_mem : hatCovX X n ω (v i) ∈ U := by
      rw [hatCovX_apply]
      exact U.smul_mem _ (U.sum_mem fun j hj ↦ U.smul_mem _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, rfl⟩))))
    rw [show v i = (d.eigval i.1)⁻¹ • hatCovX X n ω (v i) by
      rw [d.apply_eigvec i.1, smul_smul, inv_mul_cancel₀ (hv_pos i).ne', one_smul]]
    exact U.smul_mem _ hcov_mem
  let vU : Fin (n + 1) → U := fun i ↦ ⟨v i, hv_mem i⟩
  have hvU_li : LinearIndependent ℝ vU :=
    LinearIndependent.of_comp U.subtype hv_ortho.linearIndependent
  have hle : n + 1 ≤ Module.finrank ℝ U := by
    simpa [Fintype.card_fin] using hvU_li.fintype_card_le_finrank
  omega

theorem hatCovX_eq_sum_rankOne_eigvec (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    hatCovX X n ω = ∑ k ∈ Finset.range n, (hatSpecDecomp X n ω).eigval k •
      InnerProductSpace.rankOne ℝ ((hatSpecDecomp X n ω).eigvec k)
        ((hatSpecDecomp X n ω).eigvec k) := by
  let d := hatSpecDecomp X n ω
  ext x
  rw [sum_apply]
  have hsupp : ∀ k ∉ Finset.range n, (d.eigval k * ⟪d.eigvec k, x⟫_ℝ) • d.eigvec k = 0 :=
    fun k hk ↦ by
      rw [eigval_hatSpecDecomp_eq_zero_of_ge X n ω (not_lt.mp (Finset.mem_range.not.mp hk)),
        zero_mul, zero_smul]
  rw [(d.hasSum_apply x).unique (hasSum_sum_of_ne_finset_zero hsupp)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]

theorem operatorTrace_hatCovX (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) :
    (hatCovX X n ω).operatorTrace = ∑ k ∈ Finset.range n, (hatCovX X n ω).posEigval k := by
  let d := hatSpecDecomp X n ω
  conv_lhs => rw [hatCovX_eq_sum_rankOne_eigvec X n ω]
  rw [ContinuousLinearMap.operatorTrace_finset_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne,
      real_inner_self_eq_norm_sq, ← hatSpecDecomp_eigval_eq_posEigval]
    by_cases hk : (k : ℕ∞) < d.rankPos
    · rw [d.eigvec_norm k hk, one_pow, mul_one]
    · rw [d.eigvec_zero_of_ge k hk, d.eigval_eq_zero_of_ge hk, norm_zero, zero_pow two_ne_zero,
        mul_zero]
  · intro k _
    exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
      (Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass _ _))
      (exists_hilbertBasis ℝ H₁).choose_spec.choose

/-- Data-driven FPCA truncation parameter (`e:chooseTn`):
`T_n = max { j ≥ 1 : 0 < hatλ_{j-1} ∧ (m n)⁻¹ ≤ hatλ_{j-1} }` (or `0` if empty). -/
noncomputable def truncationParam (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  ((Finset.Icc 1 n).filter (fun j ↦
    0 < (hatSpecDecomp X n ω).eigval (j - 1) ∧
    (m n)⁻¹ ≤ (hatSpecDecomp X n ω).eigval (j - 1))).sup id

theorem truncationParam_def (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    truncationParam X m n ω = ((Finset.Icc 1 n).filter (fun j ↦
      0 < (hatSpecDecomp X n ω).eigval (j - 1) ∧
      (m n)⁻¹ ≤ (hatSpecDecomp X n ω).eigval (j - 1))).sup id := by rfl

theorem truncationParam_le (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    truncationParam X m n ω ≤ n :=
  Finset.sup_le fun _ hj ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2

private lemma lt_truncationParam_spec (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω)
    {j : ℕ} (hj : j < truncationParam X m n ω) :
    0 < (hatSpecDecomp X n ω).eigval j ∧ (m n)⁻¹ ≤ (hatSpecDecomp X n ω).eigval j := by
  let S := (Finset.Icc 1 n).filter (fun r ↦
    0 < (hatSpecDecomp X n ω).eigval (r - 1) ∧ (m n)⁻¹ ≤ (hatSpecDecomp X n ω).eigval (r - 1))
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : truncationParam X m n ω = 0 := by simp [truncationParam, S, h]
    omega
  obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_sup S hS_ne id
  have hr_spec := (Finset.mem_filter.mp hr_mem).2
  have hant := (hatSpecDecomp X n ω).antitone_eigval
    (show j ≤ r - 1 by have : truncationParam X m n ω = r := hr_eq; omega)
  exact ⟨hr_spec.1.trans_le hant, hr_spec.2.trans hant⟩

theorem eigval_pos_of_lt_truncationParam (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω)
    {j : ℕ} (hj : j < truncationParam X m n ω) : 0 < (hatSpecDecomp X n ω).eigval j :=
  (lt_truncationParam_spec X m n ω hj).1

theorem inv_le_eigval_of_lt_truncationParam (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω)
    {j : ℕ} (hj : j < truncationParam X m n ω) : (m n)⁻¹ ≤ (hatSpecDecomp X n ω).eigval j :=
  (lt_truncationParam_spec X m n ω hj).2

theorem eigval_truncationParam_lt (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) (hm : 0 < m n) :
    (hatSpecDecomp X n ω).eigval (truncationParam X m n ω) < (m n)⁻¹ := by
  rcases eq_or_lt_of_le (truncationParam_le X m n ω) with hTn | hTn
  · rw [hTn, eigval_hatSpecDecomp_eq_zero_of_ge X n ω le_rfl]; exact inv_pos.mpr hm
  · by_contra hge
    have hle : (m n)⁻¹ ≤ (hatSpecDecomp X n ω).eigval (truncationParam X m n ω) := not_lt.mp hge
    have hmem : truncationParam X m n ω + 1 ∈ (Finset.Icc 1 n).filter (fun r ↦
        0 < (hatSpecDecomp X n ω).eigval (r - 1) ∧
        (m n)⁻¹ ≤ (hatSpecDecomp X n ω).eigval (r - 1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hTn⟩,
        by simpa using ⟨(inv_pos.mpr hm).trans_le hle, hle⟩⟩
    have hle' : truncationParam X m n ω + 1 ≤ truncationParam X m n ω :=
      Finset.le_sup (f := id) hmem
    omega

theorem le_truncationParam_of_le_posEigval (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω)
    {K : ℕ} (hK : 1 ≤ K) (hm : 0 < m n) (hle : (m n)⁻¹ ≤ (hatCovX X n ω).posEigval (K - 1)) :
    K ≤ truncationParam X m n ω := by
  rw [← hatSpecDecomp_eigval_eq_posEigval] at hle
  have hpos : 0 < (hatSpecDecomp X n ω).eigval (K - 1) := (inv_pos.mpr hm).trans_le hle
  have hKn : K ≤ n := by
    by_contra hlt
    rw [eigval_hatSpecDecomp_eq_zero_of_ge X n ω (by omega)] at hpos
    exact lt_irrefl 0 hpos
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hK, hKn⟩, hpos, hle⟩)

/-- Empirical finite-rank spectral projection `hatProj X n T ω` onto the top `T` eigenfunctions
of `hatCovX X n ω`. -/
noncomputable def hatProj (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) : H₁ →L[ℝ] H₁ :=
  ContinuousLinearMap.finiteRankOrthoProj (hatSpecDecomp X n ω).eigvec (Finset.range T)

theorem hatProj_def (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) :
    hatProj X n T ω =
      ContinuousLinearMap.finiteRankOrthoProj (hatSpecDecomp X n ω).eigvec (Finset.range T) := by
  rfl

@[simp]
theorem hatProj_apply (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) (x : H₁) :
    hatProj X n T ω x = ∑ j ∈ Finset.range T,
      ⟪(hatSpecDecomp X n ω).eigvec j, x⟫_ℝ • (hatSpecDecomp X n ω).eigvec j :=
  ContinuousLinearMap.finiteRankOrthoProj_apply _ _ _

private lemma hatProj_eq_filter_rankPos (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) :
    hatProj X n T ω = ContinuousLinearMap.finiteRankOrthoProj (hatSpecDecomp X n ω).eigvec
      ((Finset.range T).filter (fun j : ℕ ↦ (j : ℕ∞) < (hatSpecDecomp X n ω).rankPos)) := by
  classical
  let d := hatSpecDecomp X n ω
  rw [hatProj_def, ContinuousLinearMap.finiteRankOrthoProj_def,
    ContinuousLinearMap.finiteRankOrthoProj_def]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn ↦ ?_
  rw [d.eigvec_zero_of_ge j fun hlt ↦ hjn (Finset.mem_filter.mpr ⟨hj, hlt⟩)]
  ext; simp

theorem isSymmetric_hatProj (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) :
    (hatProj X n T ω : H₁ →ₗ[ℝ] H₁).IsSymmetric :=
  ContinuousLinearMap.isSymmetric_finiteRankOrthoProj _ _

theorem isSelfAdjoint_hatProj (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) :
    IsSelfAdjoint (hatProj X n T ω) :=
  ContinuousLinearMap.isSelfAdjoint_finiteRankOrthoProj _ _

theorem isIdempotentElem_hatProj (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) :
    IsIdempotentElem (hatProj X n T ω) := by
  classical
  rw [hatProj_eq_filter_rankPos]
  exact ContinuousLinearMap.isIdempotentElem_finiteRankOrthoProj
    (hatSpecDecomp X n ω).eigvec_ortho fun j hj ↦
      (hatSpecDecomp X n ω).eigvec_norm j (Finset.mem_filter.mp hj).2

theorem norm_hatProj_le_one (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) : ‖hatProj X n T ω‖ ≤ 1 := by
  classical
  rw [hatProj_eq_filter_rankPos]
  exact ContinuousLinearMap.norm_finiteRankOrthoProj_le_one
    (hatSpecDecomp X n ω).eigvec_ortho fun j hj ↦
      (hatSpecDecomp X n ω).eigvec_norm j (Finset.mem_filter.mp hj).2

theorem norm_sub_hatProj_le_one (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) :
    ‖1 - hatProj X n T ω‖ ≤ 1 := by
  classical
  rw [hatProj_eq_filter_rankPos]
  exact ContinuousLinearMap.norm_sub_finiteRankOrthoProj_le_one
    (hatSpecDecomp X n ω).eigvec_ortho fun j hj ↦
      (hatSpecDecomp X n ω).eigvec_norm j (Finset.mem_filter.mp hj).2

theorem norm_sq_sub_hatProj (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) (x : H₁) :
    ‖(1 - hatProj X n T ω) x‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ j ∈ Finset.range T, ⟪(hatSpecDecomp X n ω).eigvec j, x⟫_ℝ ^ 2 := by
  classical
  let d := hatSpecDecomp X n ω
  let J : Finset ℕ := (Finset.range T).filter (fun j : ℕ ↦ (j : ℕ∞) < d.rankPos)
  have hpyth := ContinuousLinearMap.norm_sq_finiteRankOrthoProj_add_norm_sq_sub
    (J := J) d.eigvec_ortho (fun j hj ↦ d.eigvec_norm j (Finset.mem_filter.mp hj).2) x
  have hproj_sq :
      ‖ContinuousLinearMap.finiteRankOrthoProj d.eigvec J x‖ ^ 2 =
        ∑ j ∈ Finset.range T, ⟪d.eigvec j, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.finiteRankOrthoProj_apply, sum_inner]
    have hsum_j : ∑ j ∈ J, ⟪d.eigvec j, x⟫_ℝ *
          ⟪d.eigvec j, ∑ k ∈ J, ⟪d.eigvec k, x⟫_ℝ • d.eigvec k⟫_ℝ =
        ∑ j ∈ J, ⟪d.eigvec j, x⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq,
          d.eigvec_norm j (Finset.mem_filter.mp hj).2, one_pow, mul_one, sq]
      · intro k _ hkj; rw [inner_smul_right, d.eigvec_ortho hkj.symm, mul_zero]
      · exact fun h ↦ absurd hj h
    simp only [inner_smul_left, RCLike.conj_to_real]
    rw [hsum_j]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn ↦ ?_
    rw [d.eigvec_zero_of_ge j fun hlt ↦ hjn (Finset.mem_filter.mpr ⟨hj, hlt⟩),
      inner_zero_left, zero_pow two_ne_zero]
  rw [hatProj_eq_filter_rankPos]; linarith

theorem norm_one_sub_hatProj_le_of_le (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω)
    {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (x : H₁) :
    ‖(1 - hatProj X n T₂ ω) x‖ ≤ ‖(1 - hatProj X n T₁ ω) x‖ := by
  have hsq : ‖(1 - hatProj X n T₂ ω) x‖ ^ 2 ≤ ‖(1 - hatProj X n T₁ ω) x‖ ^ 2 := by
    rw [norm_sq_sub_hatProj, norm_sq_sub_hatProj]
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦
      ⟪(hatSpecDecomp X n ω).eigvec j, x⟫_ℝ ^ 2) (Finset.range_mono hT) fun _ _ _ ↦ sq_nonneg _
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

theorem one_sub_hatProj_comp_hatProj (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) :
    (1 - hatProj X n T ω) ∘L hatProj X n T ω = 0 := by
  have hsq : hatProj X n T ω ∘L hatProj X n T ω = hatProj X n T ω :=
    (isIdempotentElem_hatProj X n T ω).eq
  ext x
  have h := congrFun (congrArg DFunLike.coe hsq) x
  simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, zero_apply] at h ⊢
  rw [h, sub_self]

theorem hatProj_comp_one_sub_hatProj (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) :
    hatProj X n T ω ∘L (1 - hatProj X n T ω) = 0 := by
  have hsq : hatProj X n T ω ∘L hatProj X n T ω = hatProj X n T ω :=
    (isIdempotentElem_hatProj X n T ω).eq
  ext x
  have h := congrFun (congrArg DFunLike.coe hsq) x
  simp only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub,
    zero_apply] at h ⊢
  rw [h, sub_self]

theorem isSelfAdjoint_one_sub_hatProj (X : ℤ → Ω → H₁) (n T : ℕ) (ω : Ω) :
    IsSelfAdjoint (1 - hatProj X n T ω) :=
  (IsSelfAdjoint.one _).sub (isSelfAdjoint_hatProj X n T ω)

/-- Truncated empirical covariance pseudo-inverse `hatCovXInvTrunc X m n ω`:
`∑_{j < T_n} (hatλ_j)⁻¹ • (v_j ⊗ v_j)`. -/
noncomputable def hatCovXInvTrunc (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) : H₁ →L[ℝ] H₁ :=
  ContinuousLinearMap.finiteRankSpectralInv (hatSpecDecomp X n ω).eigvec
    (hatSpecDecomp X n ω).eigval (Finset.range (truncationParam X m n ω))

theorem hatCovXInvTrunc_def (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    hatCovXInvTrunc X m n ω = ContinuousLinearMap.finiteRankSpectralInv
      (hatSpecDecomp X n ω).eigvec (hatSpecDecomp X n ω).eigval
      (Finset.range (truncationParam X m n ω)) := by rfl

@[simp]
theorem hatCovXInvTrunc_apply (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) (x : H₁) :
    hatCovXInvTrunc X m n ω x = ∑ j ∈ Finset.range (truncationParam X m n ω),
      (((hatSpecDecomp X n ω).eigval j)⁻¹ * ⟪(hatSpecDecomp X n ω).eigvec j, x⟫_ℝ) •
        (hatSpecDecomp X n ω).eigvec j :=
  ContinuousLinearMap.finiteRankSpectralInv_apply _ _ _ _

theorem isSymmetric_hatCovXInvTrunc (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    (hatCovXInvTrunc X m n ω : H₁ →ₗ[ℝ] H₁).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, hatCovXInvTrunc_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm u]; ring

theorem isSelfAdjoint_hatCovXInvTrunc (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    IsSelfAdjoint (hatCovXInvTrunc X m n ω) :=
  (isSymmetric_hatCovXInvTrunc X m n ω).isSelfAdjoint

theorem hatCovXInvTrunc_comp_hatCovX (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    hatCovXInvTrunc X m n ω ∘L hatCovX X n ω = hatProj X n (truncationParam X m n ω) ω :=
  ContinuousLinearMap.finiteRankSpectralInv_comp_eq (isSymmetric_hatCovX X n ω)
    (fun j _ ↦ (hatSpecDecomp X n ω).apply_eigvec j)
    (fun _ hj ↦ (eigval_pos_of_lt_truncationParam X m n ω (Finset.mem_range.mp hj)).ne')

theorem hatCovX_comp_hatCovXInvTrunc (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    hatCovX X n ω ∘L hatCovXInvTrunc X m n ω = hatProj X n (truncationParam X m n ω) ω := by
  have hadj := ContinuousLinearMap.adjoint_comp (hatCovXInvTrunc X m n ω) (hatCovX X n ω)
  rw [hatCovXInvTrunc_comp_hatCovX, (isSelfAdjoint_hatCovX X n ω).adjoint_eq,
    (isSelfAdjoint_hatCovXInvTrunc X m n ω).adjoint_eq,
    (isSelfAdjoint_hatProj X n (truncationParam X m n ω) ω).adjoint_eq] at hadj
  exact hadj.symm

theorem hatCovXInvTrunc_comp_hatCovX_comp_hatCovXInvTrunc
    (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    hatCovXInvTrunc X m n ω ∘L hatCovX X n ω ∘L hatCovXInvTrunc X m n ω =
      hatCovXInvTrunc X m n ω := by
  rw [← ContinuousLinearMap.comp_assoc, hatCovXInvTrunc_comp_hatCovX]
  let d := hatSpecDecomp X n ω
  ext x
  rw [ContinuousLinearMap.comp_apply, hatCovXInvTrunc_apply, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [map_smul, hatProj_apply, Finset.sum_eq_single j
    (fun k _ hkj ↦ by rw [d.eigvec_ortho hkj, zero_smul]) (fun h ↦ absurd hj h),
    real_inner_self_eq_norm_sq, d.eigvec_norm j ((d.eigval_pos_iff j).mp
      (eigval_pos_of_lt_truncationParam X m n ω (Finset.mem_range.mp hj))), one_pow, one_smul]

theorem norm_hatCovXInvTrunc_le (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) (hm : 0 < m n) :
    ‖hatCovXInvTrunc X m n ω‖ ≤ m n := by
  let d := hatSpecDecomp X n ω
  rw [hatCovXInvTrunc_def]
  refine ContinuousLinearMap.norm_finiteRankSpectralInv_le d.eigvec_ortho ?_ hm.le fun j hj ↦ ?_
  · exact fun j hj ↦ d.eigvec_norm j ((d.eigval_pos_iff j).mp
      (eigval_pos_of_lt_truncationParam X m n ω (Finset.mem_range.mp hj)))
  · have hjlt := Finset.mem_range.mp hj
    have hpos := eigval_pos_of_lt_truncationParam X m n ω hjlt
    have hmul : 1 ≤ m n * d.eigval j := by
      rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hm).mp
        (inv_le_eigval_of_lt_truncationParam X m n ω hjlt)
    exact ⟨hpos, (inv_le_iff_one_le_mul₀ hpos).mpr hmul⟩

theorem one_sub_hatProj_comp_hatCovX_norm_le (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω)
    (hm : 0 < m n) :
    ‖(1 - hatProj X n (truncationParam X m n ω) ω) ∘L hatCovX X n ω‖ ≤ (m n)⁻¹ := by
  let d := hatSpecDecomp X n ω
  let T := truncationParam X m n ω
  let S := (Finset.range n).filter (fun k ↦ T ≤ k)
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hm).le fun x ↦ ?_
  have hact : ((1 - hatProj X n T ω) ∘L hatCovX X n ω) x =
      ∑ k ∈ S, (d.eigval k * ⟪d.eigvec k, x⟫_ℝ) • d.eigvec k := by
    rw [ContinuousLinearMap.comp_apply]
    conv_lhs => arg 2; rw [hatCovX_eq_sum_rankOne_eigvec X n ω]
    rw [sum_apply, map_sum]
    have hterm : ∀ k ∈ Finset.range n, (1 - hatProj X n T ω)
          ((d.eigval k • InnerProductSpace.rankOne ℝ (d.eigvec k) (d.eigvec k)) x) =
          if T ≤ k then (d.eigval k * ⟪d.eigvec k, x⟫_ℝ) • d.eigvec k else 0 := fun k _ ↦ by
      rw [smul_apply, InnerProductSpace.rankOne_apply, smul_smul, map_smul, sub_apply,
        one_apply_eq_self, hatProj_apply]
      split_ifs with hTk
      · have h0 : ∑ j ∈ Finset.range T, ⟪d.eigvec j, d.eigvec k⟫_ℝ • d.eigvec j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [d.eigvec_ortho (Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hTk)),
              zero_smul]
        rw [h0, sub_zero]
      · have hkT : k < T := lt_of_not_ge hTk
        have hproj : ∑ j ∈ Finset.range T, ⟪d.eigvec j, d.eigvec k⟫_ℝ • d.eigvec j =
            d.eigvec k := by
          rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [d.eigvec_ortho hjk, zero_smul])
            (fun h ↦ absurd (Finset.mem_range.mpr hkT) h), real_inner_self_eq_norm_sq,
            d.eigvec_norm k ((d.eigval_pos_iff k).mp
              (eigval_pos_of_lt_truncationParam X m n ω hkT)), one_pow, one_smul]
        rw [hproj, sub_self, smul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hsq : ‖((1 - hatProj X n T ω) ∘L hatCovX X n ω) x‖ ^ 2 ≤ ((m n)⁻¹ * ‖x‖) ^ 2 := by
    rw [hact, ← real_inner_self_eq_norm_sq]
    have hinner : ⟪∑ k ∈ S, (d.eigval k * ⟪d.eigvec k, x⟫_ℝ) • d.eigvec k,
          ∑ k ∈ S, (d.eigval k * ⟪d.eigvec k, x⟫_ℝ) • d.eigvec k⟫_ℝ =
        ∑ k ∈ S, (d.eigval k * ⟪d.eigvec k, x⟫_ℝ) ^ 2 * ‖d.eigvec k‖ ^ 2 := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by rw [d.eigvec_ortho hkj, mul_zero])
        (fun h ↦ absurd hj h), real_inner_self_eq_norm_sq]
      ring
    rw [hinner]
    calc ∑ k ∈ S, (d.eigval k * ⟪d.eigvec k, x⟫_ℝ) ^ 2 * ‖d.eigvec k‖ ^ 2
        ≤ ∑ k ∈ S, (d.eigval T ^ 2 * ⟪d.eigvec k, x⟫_ℝ ^ 2) * 1 := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul ?_ (by
            simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _)
              (d.norm_eigvec_le_one k) 2) (sq_nonneg _) (by positivity)
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (d.eigval_nonneg k)
            (d.antitone_eigval (Finset.mem_filter.mp hk).2) 2) (sq_nonneg _)
      _ = d.eigval T ^ 2 * ∑ k ∈ S, ⟪d.eigvec k, x⟫_ℝ ^ 2 := by simp only [mul_one, Finset.mul_sum]
      _ ≤ (m n)⁻¹ ^ 2 * ‖x‖ ^ 2 := mul_le_mul
          (pow_le_pow_left₀ (d.eigval_nonneg T) (eigval_truncationParam_lt X m n ω hm).le 2)
          (((d.summable_inner_sq x).sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans (d.bessel x))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = ((m n)⁻¹ * ‖x‖) ^ 2 := (mul_pow _ _ _).symm
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (inv_pos.mpr hm).le (norm_nonneg _))
    two_ne_zero).mp hsq

/-- Single-truncated functional principal components regression estimator (`e:rhohat`):
`hatRho X Y m n ω = hatCovYX X Y n ω ∘L hatCovXInvTrunc X m n ω`. -/
noncomputable def hatRho (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    H₁ →L[ℝ] H₂ :=
  hatCovYX X Y n ω ∘L hatCovXInvTrunc X m n ω

theorem hatRho_def (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    hatRho X Y m n ω = hatCovYX X Y n ω ∘L hatCovXInvTrunc X m n ω := by rfl

@[simp]
theorem hatRho_apply (X : ℤ → Ω → H₁) (Y : ℤ → Ω → H₂) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) (x : H₁) :
    hatRho X Y m n ω x = hatCovYX X Y n ω (hatCovXInvTrunc X m n ω x) := by rfl

theorem sub_hatRho_eq
    [MeasurableSpace H₁] [BorelSpace H₁] [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] {P : Measure Ω} (M : RegressionModel P (H₁ := H₁) (H₂ := H₂))
    {ρOp : H₁ →L[ℝ] H₂} (hρ : M.ρ = ρOp) (m : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    ρOp - hatRho M.X M.Y m n ω =
      ρOp ∘L (1 - hatProj M.X n (truncationParam M.X m n ω) ω) -
        hatCovEpsX M.ε M.X n ω ∘L hatCovXInvTrunc M.X m n ω := by
  rw [hatRho_def, hatCovYX_regressionModel M hρ, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_assoc, hatCovX_comp_hatCovXInvTrunc]
  ext x
  simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply, one_apply_eq_self, map_sub]
  abel

/-- Percentage of variance explained (PVE) truncation rule (`L424–427`):
smallest `d` such that `∑_{j < d} hatλ_j ≥ v * Tr(hatCovX)`. -/
noncomputable def pveTruncation (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) (v : ℝ) : ℕ :=
  sInf {d : ℕ | v * (hatCovX X n ω).operatorTrace ≤
    ∑ j ∈ Finset.range d, (hatCovX X n ω).posEigval j}

private lemma n_mem_pveSet (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) {v : ℝ} (hv : v ≤ 1) :
    n ∈ {d : ℕ | v * (hatCovX X n ω).operatorTrace ≤
      ∑ j ∈ Finset.range d, (hatCovX X n ω).posEigval j} := by
  have htr_nonneg : 0 ≤ (hatCovX X n ω).operatorTrace := by
    rw [operatorTrace_hatCovX]
    exact Finset.sum_nonneg fun k _ ↦ ContinuousLinearMap.posEigval_nonneg _ _
  change v * (hatCovX X n ω).operatorTrace ≤ ∑ j ∈ Finset.range n, (hatCovX X n ω).posEigval j
  rw [← operatorTrace_hatCovX]
  exact mul_le_of_le_one_left htr_nonneg hv

theorem pveTruncation_le (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) {v : ℝ} (hv : v ≤ 1) :
    pveTruncation X n ω v ≤ n := Nat.sInf_le (n_mem_pveSet X n ω hv)
theorem pveTruncation_spec (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) {v : ℝ} (hv : v ≤ 1) :
    v * (hatCovX X n ω).operatorTrace ≤
      ∑ j ∈ Finset.range (pveTruncation X n ω v), (hatCovX X n ω).posEigval j :=
  Nat.sInf_mem ⟨n, n_mem_pveSet X n ω hv⟩
theorem pveTruncation_min (X : ℤ → Ω → H₁) (n : ℕ) (ω : Ω) (v : ℝ) {d : ℕ}
    (hd : v * (hatCovX X n ω).operatorTrace ≤
      ∑ j ∈ Finset.range d, (hatCovX X n ω).posEigval j) :
    pveTruncation X n ω v ≤ d := Nat.sInf_le hd

end SpectralTruncationAndEstimator

section HilbertSettingAndMoments

/-- **Assumption `a:hilbertsetting`** (with causal error independence `a:errorind`) on a
regression model `M` with separable Hilbert space `H₁` and Banach response space `H₂`. -/
structure HilbertSetting
    {H₁ H₂ Ω E : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    [MeasurableSpace H₂] [BorelSpace H₂]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (M : RegressionModel P (H₁ := H₁) (H₂ := H₂)) where
  /-- Bounded linear regression operator `ρOp : H₁ →L[ℝ] H₂`. -/
  ρOp : H₁ →L[ℝ] H₂
  /-- Identification `M.ρ = ρOp`. -/
  hρ : M.ρ = ρOp
  /-- Causal innovation functional generating `X_k` up to law. -/
  fX : (ℕ → E) → H₁
  /-- Borel measurability of `fX`. -/
  measurable_fX : Measurable fX
  /-- $L^4$-$m$-approximability of `causalFunProcess fX` under `μ`. -/
  l4_mApprox : ProbabilityTheory.IsLpMApproximable fX μ 4
  /-- Process distribution equality `(M.X k)_{k ∈ ℤ} =^d (causalFunProcess fX k)_{k ∈ ℤ}`. -/
  map_X_eq : P.map (fun ω (k : ℤ) ↦ M.X k ω) =
    (Measure.infinitePi fun _ : ℤ ↦ μ).map (fun z (k : ℤ) ↦ causalFunProcess fX k z)
  /-- Zero mean covariate assumption `E[X] = 0`. -/
  mean_Xstar : ∫ ω, M.Xstar ω ∂P = 0
  /-- Fourth-moment integrability `E‖ε‖⁴ < ∞`. -/
  memLp_εstar_four : MemLp M.εstar 4 P
  /-- Standing Assumption `a:errorind` for `(M.X, M.ε)`. -/
  errorIndep : IsErrorIndep M

namespace HilbertSetting

variable {H₁ H₂ Ω E : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
  [MeasurableSpace H₂] [BorelSpace H₂]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {M : RegressionModel P (H₁ := H₁) (H₂ := H₂)}

theorem identDistrib_X_causal (hs : HilbertSetting P μ M) :
    IdentDistrib (fun ω (k : ℤ) ↦ M.X k ω) (fun z (k : ℤ) ↦ causalFunProcess hs.fX k z)
      P (Measure.infinitePi fun _ : ℤ ↦ μ) :=
  ⟨(measurable_pi_iff.mpr M.measurable_X).aemeasurable,
    (measurable_pi_iff.mpr fun k ↦ measurable_causalFunProcess hs.measurable_fX k).aemeasurable,
    hs.map_X_eq⟩

theorem identDistrib_X_coord (hs : HilbertSetting P μ M) (k : ℤ) :
    IdentDistrib (M.X k) (causalFunProcess hs.fX k) P (Measure.infinitePi fun _ : ℤ ↦ μ) :=
  hs.identDistrib_X_causal.comp (measurable_pi_apply k)

theorem memLp_X_four (hs : HilbertSetting P μ M) (k : ℤ) : MemLp (M.X k) 4 P :=
  (hs.identDistrib_X_coord k).memLp_iff.mpr
    ((identDistrib_causalFunProcess hs.measurable_fX μ k 0).memLp_iff.mpr hs.l4_mApprox.memLp)

theorem memLp_Xstar_four (hs : HilbertSetting P μ M) : MemLp M.Xstar 4 P :=
  (M.stationary_X 0).memLp_iff.mp (hs.memLp_X_four 0)

theorem memLp_ε_four (hs : HilbertSetting P μ M) (k : ℤ) : MemLp (M.ε k) 4 P :=
  (M.identDistrib_ε k).memLp_iff.mpr hs.memLp_εstar_four

end HilbertSetting

end HilbertSettingAndMoments

section IntegralKernelRemark

/-- Integral operator `x ↦ (t ↦ ∫ u, ρ (t, u) * x u du)` from `L²[0,1]` to `C[0,1]`
(`L474–477`). -/
noncomputable def kernelIntegralOp (ρ : C(unitInterval × unitInterval, ℝ)) :
    MeasureTheory.Lp ℝ 2 (volume : Measure unitInterval) →L[ℝ] C(unitInterval, ℝ) :=
  let toL2 : C(unitInterval, ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 (volume : Measure unitInterval) :=
    ContinuousMap.toLp 2 (volume : Measure unitInterval) ℝ
  let k : unitInterval → MeasureTheory.Lp ℝ 2 (volume : Measure unitInterval) :=
    fun t ↦ toL2 (ρ.curry t)
  have hk_cont : Continuous k := toL2.continuous.comp ρ.curry.continuous
  LinearMap.mkContinuous
    { toFun := fun x ↦
        { toFun := fun t ↦ ⟪k t, x⟫_ℝ
          continuous_toFun := continuous_inner.comp (hk_cont.prodMk continuous_const) }
      map_add' := fun x y ↦ by ext t; dsimp; exact inner_add_right _ _ _
      map_smul' := fun c x ↦ by ext t; dsimp; exact inner_smul_right _ _ _ }
    (‖toL2‖ * ‖ρ‖) fun x ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ by
      have hslice : ‖ρ.curry t‖ ≤ ‖ρ‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg ρ)).mpr fun u ↦
          ContinuousMap.norm_coe_le_norm ρ (t, u)
      have hkt : ‖k t‖ ≤ ‖toL2‖ * ‖ρ‖ :=
        (toL2.le_opNorm (ρ.curry t)).trans
          (mul_le_mul_of_nonneg_left hslice (norm_nonneg toL2))
      change |⟪k t, x⟫_ℝ| ≤ ‖toL2‖ * ‖ρ‖ * ‖x‖
      exact (abs_real_inner_le_norm (k t) x).trans
        (mul_le_mul_of_nonneg_right hkt (norm_nonneg x))

theorem kernelIntegralOp_apply (ρ : C(unitInterval × unitInterval, ℝ))
    (x : MeasureTheory.Lp ℝ 2 (volume : Measure unitInterval)) (t : unitInterval) :
    kernelIntegralOp ρ x t = ∫ u : unitInterval, ρ (t, u) * x u ∂volume := by
  simp only [kernelIntegralOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.coe_mk]
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure unitInterval) (𝕜 := ℝ)
    (ρ.curry t)] with u hu
  rw [RCLike.inner_apply, conj_trivial, hu, ContinuousMap.curry_apply, mul_comm]

/-- **Integral-Kernel Remark (`L473–489`, with `≤` Hölder repair):**
if `ρ ∈ C([0,1]², ℝ)` satisfies `|ρ(t,u) - ρ(s,u)| ≤ a(u) |t - s|^α` a.e. for some `a ∈ L²[0,1]`,
then `|kernelIntegralOp ρ x t - kernelIntegralOp ρ x s| ≤ ‖a‖_{L²} ‖x‖_{L²} |t - s|^α`, so
Assumption `a:continuoussetting`(b) holds. (The paper writes strict `<`, which fails at
`t = s`; `≤` is the true condition.) -/
theorem kernelIntegralOp_holder_remark (ρ : C(unitInterval × unitInterval, ℝ))
    {a : MeasureTheory.Lp ℝ 2 (volume : Measure unitInterval)} {α : ℝ}
    (hρ : ∀ t s : unitInterval, ∀ᵐ u ∂(volume : Measure unitInterval),
      |ρ (t, u) - ρ (s, u)| ≤ a u * |(t : ℝ) - (s : ℝ)| ^ α)
    (x : MeasureTheory.Lp ℝ 2 (volume : Measure unitInterval)) (t s : unitInterval) :
    |kernelIntegralOp ρ x t - kernelIntegralOp ρ x s| ≤
      ‖a‖ * ‖x‖ * |(t : ℝ) - (s : ℝ)| ^ α := by
  let toL2 : C(unitInterval, ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 (volume : Measure unitInterval) :=
    ContinuousMap.toLp 2 (volume : Measure unitInterval) ℝ
  let diff : MeasureTheory.Lp ℝ 2 (volume : Measure unitInterval) :=
    toL2 (ρ.curry t - ρ.curry s)
  have hdiff_eq : kernelIntegralOp ρ x t - kernelIntegralOp ρ x s = ⟪diff, x⟫_ℝ := by
    simp only [kernelIntegralOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousMap.coe_mk]
    rw [← inner_sub_left, ← map_sub]
  have hnorm_diff : ‖diff‖ ≤ ‖a‖ * |(t : ℝ) - (s : ℝ)| ^ α := by
    have hae : ∀ᵐ u ∂(volume : Measure unitInterval),
        ‖diff u‖ ≤ ‖|(t : ℝ) - (s : ℝ)| ^ α • a u‖ := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure unitInterval) (𝕜 := ℝ)
        (ρ.curry t - ρ.curry s), hρ t s] with u hu hle
      change |diff u| ≤ |(|(t : ℝ) - (s : ℝ)| ^ α * a u)|
      rw [hu, ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.curry_apply,
        ContinuousMap.curry_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact (hle.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.rpow_nonneg (abs_nonneg _) _))).trans_eq (mul_comm _ _)
    have he := eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable diff) hae
    rw [show (fun u ↦ |(t : ℝ) - (s : ℝ)| ^ α • a u) =
        |(t : ℝ) - (s : ℝ)| ^ α • (a : unitInterval → ℝ) from rfl, eLpNorm_const_smul,
      Real.eNorm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at he
    rw [mul_comm ‖a‖, MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
    have hfin : ENNReal.ofReal (|(t : ℝ) - (s : ℝ)| ^ α) * eLpNorm a 2 volume ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp a).eLpNorm_ne_top
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _)] using
      ENNReal.toReal_mono hfin he
  rw [hdiff_eq]
  exact (abs_real_inner_le_norm diff x).trans
    (by nlinarith [norm_nonneg x, norm_nonneg diff, hnorm_diff])

end IntegralKernelRemark

end

end Papers.arxiv_2105_01412
