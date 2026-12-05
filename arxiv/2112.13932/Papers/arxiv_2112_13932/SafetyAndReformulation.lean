module

public import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinConcentration
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2112_13932.ResidualBounds

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Probability.Moments.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Summers, Maryam Kamgarpour,
   "Distributionally Robust Bootstrap Optimization", arXiv:2112.13932,
   https://arxiv.org/abs/2112.13932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Bootstrap Estimate Tail Bounds and Concentration-Conditional Safety Reductions

Formalizes Lemma 1 and the concentration-conditional safety implications
of Section IV of:

* Tyler Summers, Maryam Kamgarpour, *Distributionally Robust Bootstrap Optimization*,
  `arXiv:2112.13932v1` (2021).

Note: Because Theorem 1 is refuted in `Refutations.lean`,
Corollary 1 and the expected-value theorem when instantiated with Theorem 1's
radius are not formalized; `outOfSample_safety_guarantee_of_concentration` and
`expected_value_safety_guarantee_of_concentration` establish the underlying valid safety reductions
for any valid Wasserstein concentration radius $\epsilon$. Theorem 3 and Section V are formalized in
`Reformulation.lean`.

## Main results

- `bootstrapParamEstimate_eq_add_olsMatrix` (equation (16)), `convexOn_norm_bootstrapParamEstimate`,
  `lipschitzWith_norm_bootstrapParamEstimate`, `lem_betabound_conditional`,
  `lem_betabound_unconditional`, `hasLightTail_paramDist_centeredEmpirical` (Lemma 1, lines
  647–658): algebraic decomposition, convexity/Lipschitz properties, and
  both conditional and unconditional exponential tail finiteness
  $\mathbf{E}[\exp(\eta \|\hat{\beta}_n^*\|_2^\alpha)] < \infty$.
- `outOfSample_safety_guarantee_of_concentration`: for any radius $\epsilon$ satisfying
  $P(d_q(\Phi(F), \Phi_k^*(\hat{F}_n)) \ge \epsilon) \le \delta$, any DR-feasible decision
  $\hat{x}_{n,k}^*$ satisfies $P(\rho_{\Phi(F)}(a_j(\hat{\beta}_n)^T \hat{x}_{n,k}^* -
  b_j(\hat{\beta}_n)) \le \Delta_j) \ge 1 - \delta$.
- `AlphaSubExpNoiseAssumption.integral_olsEstimator_eq` ($\mathbf{E}[\hat{\beta}_n] = \beta$),
  `integral_paramDist_affine_eq`, and `expected_value_safety_guarantee_of_concentration`:
  expected-value out-of-sample safety reduction under OLS unbiasedness and affine constraints.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_13932

open MeasureTheory ProbabilityTheory Matrix ChanceConstrained
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### Lemma 1: Algebraic Decomposition and Exponential Tail of the Bootstrap Estimate -/

/-- Equation (16) and unnumbered display in the proof of Lemma 1 (`\label{betabound}`, lines
650–656): under invertible Gram matrix $X_n^T X_n$, for regression data
$y_n = X_n \beta + \varepsilon_n$, OLS estimate $\hat{\beta}_n = (X_n^T X_n)^{-1} X_n^T y_n$, and
bootstrap data $y_n^* = X_n \hat{\beta}_n + \varepsilon_n^*$, the bootstrap estimate satisfies
$$\hat{\beta}_n^* = (X_n^T X_n)^{-1} X_n^T y_n^* =
  \beta + (X_n^T X_n)^{-1} X_n^T (\varepsilon_n + \varepsilon_n^*).$$ -/
theorem bootstrapParamEstimate_eq_add_olsMatrix {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (gramMatrix X).det) (β : EuclideanSpace ℝ (Fin p))
    (ε εStar : EuclideanSpace ℝ (Fin n)) :
    bootstrapParamEstimate X (olsEstimator X (linearRegressionData X β ε)) εStar =
      β + (olsMatrix X).toEuclideanLin (ε + εStar) := by
  rw [bootstrapParamEstimate_def, bootstrapData_def,
    olsEstimator_linearRegressionData hX _ εStar,
    olsEstimator_linearRegressionData hX β ε, map_add, add_assoc]

/-- In the proof of Lemma 1 (`\label{betabound}`, line 657): the norm of the bootstrap estimate
$v \mapsto \|\beta + (X_n^T X_n)^{-1} X_n^T v\|_2$ is convex in
$v = \varepsilon_n + \varepsilon_n^*$ as the composition of the Euclidean norm with an affine
map. -/
theorem convexOn_norm_bootstrapParamEstimate {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    ConvexOn ℝ Set.univ
      (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖β + (olsMatrix X).toEuclideanLin v‖) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have haff : β + (olsMatrix X).toEuclideanLin (a • u + b • v) =
      a • (β + (olsMatrix X).toEuclideanLin u) +
        b • (β + (olsMatrix X).toEuclideanLin v) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, ← add_smul, hab,
      one_smul]
  dsimp only
  rw [haff, smul_eq_mul, smul_eq_mul]
  exact (norm_add_le _ _).trans
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])

/-- In the proof of Lemma 1 (`\label{betabound}`, line 657): the function
$v \mapsto \|\beta + (X_n^T X_n)^{-1} X_n^T v\|_2$ is Lipschitz continuous with Lipschitz constant
$L = \|(X_n^T X_n)^{-1} X_n^T\|$. -/
theorem lipschitzWith_norm_bootstrapParamEstimate {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    LipschitzWith ‖olsMatrix X‖₊
      (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖β + (olsMatrix X).toEuclideanLin v‖) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, coe_nnNorm]
  have h1 : |‖β + (olsMatrix X).toEuclideanLin u‖ -
      ‖β + (olsMatrix X).toEuclideanLin v‖| ≤
      ‖(olsMatrix X).toEuclideanLin (u - v)‖ := by
    have hsub : (β + (olsMatrix X).toEuclideanLin u) -
        (β + (olsMatrix X).toEuclideanLin v) =
        (olsMatrix X).toEuclideanLin (u - v) := by
      rw [add_sub_add_left_eq_sub, ← map_sub]
    simpa [hsub] using abs_norm_sub_norm_le
      (β + (olsMatrix X).toEuclideanLin u) (β + (olsMatrix X).toEuclideanLin v)
  exact h1.trans ((olsMatrix X).l2_opNorm_mulVec (u - v))

/-- Lemma 1 (`\label{betabound}`, lines 647–649) for the conditional bootstrap distribution
$\hat{\beta}_n^* \sim \Phi_{\hat{\beta}_n}(\hat{F}_n)$: for any sample size $n > 0$, data vector
$y_n \in \mathbb{R}^n$, and exponent $\alpha > 0$, every component of
$\varepsilon_n^* \sim \hat{F}_n$ is bounded by
$R = \max_{i} |\hat{\varepsilon}_{ni} - \bar{\hat{\varepsilon}}_n|$, so the bootstrap parameter
distribution $\Phi_{\hat{\beta}_n}(\hat{F}_n)$ is compactly supported and satisfies
$\mathbf{E}_{\hat{\beta}_n^* \sim \Phi(\hat{F}_n)}[\exp(\eta \|\hat{\beta}_n^*\|_2^\alpha)] <
\infty$ for every $\eta > 0$ (in particular, `MeasureTheory.HasLightTail`). -/
theorem lem_betabound_conditional {n p : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin n))
    {α : ℝ} (hα : 0 < α) :
    ∃ η > (0 : ℝ),
      ∫⁻ b, ENNReal.ofReal (Real.exp (η * ‖b‖ ^ α))
        ∂(paramDist X β₀ (centeredEmpiricalResidualDist X y)) < ⊤ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let cRes : Fin n → ℝ := (centeredEstimatedResiduals X y).ofLp
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |cRes i|)
  have hM_nn : 0 ≤ M :=
    (abs_nonneg (cRes ⟨0, hn⟩)).trans (Finset.le_sup' (fun i ↦ |cRes i|) (Finset.mem_univ _))
  have hcRes_le : ∀ i : Fin n, |cRes i| ≤ M := fun i ↦
    Finset.le_sup' (fun j ↦ |cRes j|) (Finset.mem_univ i)
  have hFhat_prob : IsProbabilityMeasure (centeredEmpiricalResidualDist X y) := by
    rw [centeredEmpiricalResidualDist_def, empiricalResidualDist_def]
    infer_instance
  have hparam_prob : IsProbabilityMeasure
      (paramDist X β₀ (centeredEmpiricalResidualDist X y)) := by
    rw [paramDist_def]
    have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin n) ↦
        β₀ + (olsMatrix X).toEuclideanLin ε) :=
      continuous_const.add (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional
    exact ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let B : ℝ := ‖β₀‖ + ‖olsMatrix X‖ * (Real.sqrt n * M)
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨1, zero_lt_one, ?_⟩
  -- Since the empirical measure is supported on the finite set of n^n resampled vectors,
  -- we bound the integrand by a finite constant on the support of `paramDist`.
  have hFhat_ae : ∀ᵐ x ∂(centeredEmpiricalResidualDist X y), |x| ≤ M := by
    rw [ae_iff, centeredEmpiricalResidualDist_def, empiricalResidualDist_def]
    change ((TauCeti.Probability.empiricalFiniteMeasure cRes : Measure ℝ)
      {x : ℝ | |x| ≤ M}ᶜ) = 0
    rw [TauCeti.Probability.empiricalFiniteMeasure_apply
      (measurableSet_le continuous_abs.measurable measurable_const).compl]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
    have hi : cRes i ∈ {x : ℝ | |x| ≤ M} := hcRes_le i
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hi) _
  have hpi_ae : ∀ᵐ v ∂(Measure.pi fun _ : Fin n ↦ centeredEmpiricalResidualDist X y),
      ∀ i : Fin n, |v i| ≤ M := by
    rw [Filter.eventually_all]
    intro i
    exact (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ centeredEmpiricalResidualDist X y) i).quasiMeasurePreserving.ae hFhat_ae
  have hiid_ae : ∀ᵐ ε ∂(iidResidualVecDist n (centeredEmpiricalResidualDist X y)),
      ‖ε‖ ≤ Real.sqrt n * M := by
    rw [iidResidualVecDist_def, ae_map_iff (WithLp.measurable_toLp 2 _).aemeasurable
      (measurableSet_le measurable_norm measurable_const)]
    refine hpi_ae.mono fun v hv ↦ ?_
    have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        (Real.sqrt n * M) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc ∑ i : Fin n, ‖v i‖ ^ 2
          ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact sq_le_sq.mpr (by simpa [abs_of_nonneg hM_nn] using hv i)
        _ = (n : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hparam_ae : ∀ᵐ b ∂(paramDist X β₀ (centeredEmpiricalResidualDist X y)),
      ‖b‖ ≤ B := by
    have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin n) ↦
        β₀ + (olsMatrix X).toEuclideanLin ε) :=
      continuous_const.add (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional
    rw [paramDist_def, ae_map_iff hcont.aemeasurable
      (measurableSet_le measurable_norm measurable_const)]
    refine hiid_ae.mono fun ε hε ↦ ?_
    calc ‖β₀ + (olsMatrix X).toEuclideanLin ε‖
        ≤ ‖β₀‖ + ‖(olsMatrix X).toEuclideanLin ε‖ := norm_add_le _ _
      _ ≤ ‖β₀‖ + ‖olsMatrix X‖ * ‖ε‖ := by
          have h1 : ‖(olsMatrix X).toEuclideanLin ε‖ ≤ ‖olsMatrix X‖ * ‖ε‖ :=
            (olsMatrix X).l2_opNorm_mulVec ε
          linarith
      _ ≤ ‖β₀‖ + ‖olsMatrix X‖ * (Real.sqrt n * M) := by
          have h2 : ‖olsMatrix X‖ * ‖ε‖ ≤ ‖olsMatrix X‖ * (Real.sqrt n * M) :=
            mul_le_mul_of_nonneg_left hε (norm_nonneg _)
          linarith
  calc ∫⁻ b, ENNReal.ofReal (Real.exp (1 * ‖b‖ ^ α))
        ∂(paramDist X β₀ (centeredEmpiricalResidualDist X y))
      ≤ ∫⁻ _b, ENNReal.ofReal (Real.exp (1 * B ^ α))
          ∂(paramDist X β₀ (centeredEmpiricalResidualDist X y)) := by
        refine lintegral_mono_ae (hparam_ae.mono fun b hb ↦ ?_)
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        rw [one_mul, one_mul]
        exact Real.rpow_le_rpow (norm_nonneg b) hb hα.le
    _ = ENNReal.ofReal (Real.exp (1 * B ^ α)) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- The conditional bootstrap parameter distribution $\Phi_{\hat{\beta}_n}(\hat{F}_n)$ satisfies
`MeasureTheory.HasLightTail` for any $n > 0$. -/
theorem hasLightTail_paramDist_centeredEmpirical {n p : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.HasLightTail (paramDist X β₀ (centeredEmpiricalResidualDist X y)) := by
  rw [MeasureTheory.hasLightTail_iff]
  exact ⟨2, zero_lt_two, lem_betabound_conditional hn X β₀ y zero_lt_two⟩

private lemma vectorMean_abs_le_norm {n : ℕ} (hn : 0 < n) (v : EuclideanSpace ℝ (Fin n)) :
    |vectorMean v| ≤ ‖v‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_sum : (∑ i : Fin n, |v.ofLp i|) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun i ↦ |v.ofLp i|)
  have h1 : |∑ i : Fin n, v.ofLp i| ≤ Real.sqrt n * ‖v‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsq2 : (∑ i : Fin n, |v.ofLp i|) ^ 2 ≤ (Real.sqrt n * ‖v‖) ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt hn_pos.le]
    exact (Real.le_sqrt_of_sq_le hsq2).trans_eq (Real.sqrt_sq (by positivity))
  have hmean : |vectorMean v| = (n : ℝ)⁻¹ * |∑ i : Fin n, v.ofLp i| := by
    rw [vectorMean_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hns : (n : ℝ)⁻¹ * Real.sqrt n ≤ 1 := by
    rw [inv_mul_le_iff₀ hn_pos, mul_one]
    exact Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
  calc |vectorMean v|
      = (n : ℝ)⁻¹ * |∑ i : Fin n, v.ofLp i| := hmean
    _ ≤ (n : ℝ)⁻¹ * (Real.sqrt n * ‖v‖) := by gcongr
    _ = ((n : ℝ)⁻¹ * Real.sqrt n) * ‖v‖ := by ring
    _ ≤ 1 * ‖v‖ := by gcongr
    _ = ‖v‖ := one_mul _

/-- Lemma 1 (`\label{betabound}`, lines 647–658) for the unconditional joint bootstrap parameter
distribution: when $\varepsilon_n \sim F^{\otimes n}$ satisfies Assumption 1 and conditionally
$\varepsilon_n^* \sim \hat{F}_n^{\otimes n}$ is resampled with replacement from the centered
estimated residuals, the unconditional bootstrap estimate
$\hat{\beta}_n^* = \beta + (X_n^T X_n)^{-1} X_n^T (\varepsilon_n + \varepsilon_n^*)$
satisfies $\mathbf{E}[\exp(\eta \|\hat{\beta}_n^*\|_2^\alpha)] < \infty$ for some $\eta > 0$. -/
theorem lem_betabound_unconditional {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : IsUnit (gramMatrix X).det) (β : EuclideanSpace ℝ (Fin p))
    {ε : Fin n → Ω → ℝ} {F : Measure ℝ} {σ α K : ℝ}
    (hA : AlphaSubExpNoiseAssumption P n ε F σ α K) :
    ∃ η > (0 : ℝ),
      ∫⁻ z : Ω × (Fin n → Fin n),
        ENNReal.ofReal (Real.exp (η * ‖
          let εVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ε i z.1
          let y := linearRegressionData X β εVec
          let cRes := (centeredEstimatedResiduals X y).ofLp
          let εStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ cRes (z.2 i)
          bootstrapParamEstimate X (olsEstimator X y) εStar‖ ^ α))
        ∂(P.prod (uniformOn (Set.univ : Set (Fin n → Fin n)))) < ⊤ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hα_pos : 0 < α := by linarith [hA.two_lt_alpha]
  let C_lip : ℝ := ‖olsMatrix X‖ * (1 + Real.sqrt n * (2 * (1 + ‖projMatrix X‖)))
  have hC_nn : 0 ≤ C_lip := by positivity
  let A₀ : ℝ := 2 ^ α * ‖β‖ ^ α
  let B₁ : ℝ := 2 ^ α * (C_lip * (n : ℝ)) ^ α
  have hB₁_nn : 0 ≤ B₁ := by positivity
  have hnorm_bound : ∀ z : Ω × (Fin n → Fin n),
      let εVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ε i z.1
      let y := linearRegressionData X β εVec
      let cRes := (centeredEstimatedResiduals X y).ofLp
      let εStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ cRes (z.2 i)
      ‖bootstrapParamEstimate X (olsEstimator X y) εStar‖ ^ α ≤
        A₀ + B₁ * ∑ i : Fin n, |ε i z.1| ^ α := by
    intro z
    dsimp only
    let εVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ε i z.1
    let y := linearRegressionData X β εVec
    let eHat := estimatedResiduals X y
    let εStar : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦ (centeredEstimatedResiduals X y).ofLp (z.2 i)
    have heHat_eq : eHat = εVec - (projMatrix X).toEuclideanLin εVec :=
      sub_eq_iff_eq_add.mp (estimatedResiduals_sub_eq_neg_projMatrix hX β εVec) |>.trans
        (by rw [neg_add_eq_sub])
    have heHat_norm : ‖eHat‖ ≤ (1 + ‖projMatrix X‖) * ‖εVec‖ := by
      rw [heHat_eq]
      have hproj_norm : ‖(projMatrix X).toEuclideanLin εVec‖ ≤ ‖projMatrix X‖ * ‖εVec‖ :=
        (projMatrix X).l2_opNorm_mulVec εVec
      calc ‖εVec - (projMatrix X).toEuclideanLin εVec‖
          ≤ ‖εVec‖ + ‖(projMatrix X).toEuclideanLin εVec‖ := norm_sub_le _ _
        _ ≤ ‖εVec‖ + ‖projMatrix X‖ * ‖εVec‖ := add_le_add le_rfl hproj_norm
        _ = (1 + ‖projMatrix X‖) * ‖εVec‖ := by ring
    have hcRes_le : ∀ r : Fin n,
        |(centeredEstimatedResiduals X y).ofLp r| ≤ 2 * (1 + ‖projMatrix X‖) * ‖εVec‖ := by
      intro r
      rw [centeredEstimatedResiduals_def, centerVector_apply]
      have h1 : |eHat.ofLp r| ≤ ‖eHat‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le eHat r
      have h2 : |vectorMean eHat| ≤ ‖eHat‖ := vectorMean_abs_le_norm hn eHat
      calc |eHat.ofLp r - vectorMean eHat|
          ≤ |eHat.ofLp r| + |vectorMean eHat| := abs_sub _ _
        _ ≤ ‖eHat‖ + ‖eHat‖ := add_le_add h1 h2
        _ = 2 * ‖eHat‖ := by ring
        _ ≤ 2 * ((1 + ‖projMatrix X‖) * ‖εVec‖) := by gcongr
        _ = 2 * (1 + ‖projMatrix X‖) * ‖εVec‖ := by ring
    have hεStar_norm : ‖εStar‖ ≤ Real.sqrt n * (2 * (1 + ‖projMatrix X‖) * ‖εVec‖) := by
      let R : ℝ := 2 * (1 + ‖projMatrix X‖) * ‖εVec‖
      have hR_nn : 0 ≤ R := by positivity
      have hsq : ‖εStar‖ ^ 2 ≤ (Real.sqrt n * R) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        calc ∑ i : Fin n, ‖(centeredEstimatedResiduals X y).ofLp (z.2 i)‖ ^ 2
            ≤ ∑ _i : Fin n, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]
              exact sq_le_sq.mpr (by simpa [abs_of_nonneg hR_nn] using hcRes_le (z.2 i))
          _ = (n : ℝ) * R ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
    let Mε : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |ε i z.1|
    have hMε_nn : 0 ≤ Mε :=
      (abs_nonneg (ε ⟨0, hn⟩ z.1)).trans (Finset.le_sup' (fun i ↦ |ε i z.1|) (Finset.mem_univ _))
    have hεVec_le : ‖εVec‖ ≤ (n : ℝ) * Mε := by
      have hsq : ‖εVec‖ ^ 2 ≤ ((n : ℝ) * Mε) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        calc ∑ i : Fin n, ‖ε i z.1‖ ^ 2
            ≤ ∑ _i : Fin n, Mε ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]
              exact sq_le_sq.mpr (by
                rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hMε_nn]
                exact Finset.le_sup' (fun j ↦ |ε j z.1|) (Finset.mem_univ i))
          _ = (n : ℝ) * Mε ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ 2 * Mε ^ 2 := mul_le_mul_of_nonneg_right hn_le_sq (sq_nonneg Mε)
          _ = ((n : ℝ) * Mε) ^ 2 := by ring
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hβ_le : ‖bootstrapParamEstimate X (olsEstimator X y) εStar‖ ≤
        ‖β‖ + C_lip * (n : ℝ) * Mε := by
      rw [bootstrapParamEstimate_eq_add_olsMatrix hX β εVec εStar]
      have hols_norm : ‖(olsMatrix X).toEuclideanLin (εVec + εStar)‖ ≤
          ‖olsMatrix X‖ * ‖εVec + εStar‖ :=
        (olsMatrix X).l2_opNorm_mulVec (εVec + εStar)
      calc ‖β + (olsMatrix X).toEuclideanLin (εVec + εStar)‖
          ≤ ‖β‖ + ‖(olsMatrix X).toEuclideanLin (εVec + εStar)‖ := norm_add_le _ _
        _ ≤ ‖β‖ + ‖olsMatrix X‖ * ‖εVec + εStar‖ := add_le_add le_rfl hols_norm
        _ ≤ ‖β‖ + ‖olsMatrix X‖ * (‖εVec‖ + ‖εStar‖) := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖β‖ + ‖olsMatrix X‖ *
              (‖εVec‖ + Real.sqrt n * (2 * (1 + ‖projMatrix X‖) * ‖εVec‖)) := by gcongr
        _ = ‖β‖ + C_lip * ‖εVec‖ := by dsimp [C_lip]; ring
        _ ≤ ‖β‖ + C_lip * ((n : ℝ) * Mε) := by gcongr
        _ = ‖β‖ + C_lip * (n : ℝ) * Mε := by ring
    have hMε_pow : Mε ^ α ≤ ∑ i : Fin n, |ε i z.1| ^ α := by
      have hS_nn : 0 ≤ ∑ i : Fin n, |ε i z.1| ^ α :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) α
      have hle_sum : Mε ≤ (∑ i : Fin n, |ε i z.1| ^ α) ^ (1 / α) := by
        refine Finset.sup'_le _ _ fun i _ ↦ ?_
        have h1 : |ε i z.1| ^ α ≤ ∑ j : Fin n, |ε j z.1| ^ α :=
          Finset.single_le_sum (f := fun j ↦ |ε j z.1| ^ α)
            (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) α) (Finset.mem_univ i)
        calc |ε i z.1|
            = (|ε i z.1| ^ α) ^ (1 / α) := by
              rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hα_pos.ne', Real.rpow_one]
          _ ≤ (∑ j : Fin n, |ε j z.1| ^ α) ^ (1 / α) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) α) h1 (by positivity)
      calc Mε ^ α
          ≤ ((∑ i : Fin n, |ε i z.1| ^ α) ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow hMε_nn hle_sum hα_pos.le
        _ = ∑ i : Fin n, |ε i z.1| ^ α := by
            rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hmax_le : ‖β‖ + C_lip * (n : ℝ) * Mε ≤ 2 * max ‖β‖ (C_lip * (n : ℝ) * Mε) := by
      linarith [le_max_left ‖β‖ (C_lip * (n : ℝ) * Mε), le_max_right ‖β‖ (C_lip * (n : ℝ) * Mε)]
    calc ‖bootstrapParamEstimate X (olsEstimator X y) εStar‖ ^ α
        ≤ (2 * max ‖β‖ (C_lip * (n : ℝ) * Mε)) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) (hβ_le.trans hmax_le) hα_pos.le
      _ = 2 ^ α * (max ‖β‖ (C_lip * (n : ℝ) * Mε)) ^ α :=
          Real.mul_rpow zero_le_two (le_max_iff.mpr (Or.inl (norm_nonneg _)))
      _ ≤ 2 ^ α * (‖β‖ ^ α + (C_lip * (n : ℝ) * Mε) ^ α) := by
          gcongr
          rcases le_total ‖β‖ (C_lip * (n : ℝ) * Mε) with hle | hle
          · rw [max_eq_right hle]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) α)
          · rw [max_eq_left hle]; exact le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) α)
      _ = A₀ + B₁ * Mε ^ α := by
          rw [Real.mul_rpow (by positivity) hMε_nn]
          dsimp [A₀, B₁]; ring
      _ ≤ A₀ + B₁ * ∑ i : Fin n, |ε i z.1| ^ α := by gcongr
  let s₀ : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ psiOrliczNorm α (ε i) P
  have hs₀_pos : 0 < s₀ := by
    have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ psiOrliczNorm α (ε i) P :=
      (psiOrliczNorm_nonneg α (ε ⟨0, hn⟩) P).trans
        (Finset.le_sup' (fun i : Fin n ↦ psiOrliczNorm α (ε i) P) (Finset.mem_univ _))
    linarith
  let t₀ : ℝ := s₀⁻¹ ^ α
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (inv_pos.mpr hs₀_pos) α
  let η : ℝ := min 1 (t₀ / max B₁ 1)
  have hη_pos : 0 < η :=
    lt_min zero_lt_one (div_pos ht₀_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
  have hηB₁_le : η * B₁ ≤ t₀ := by
    have h1 : η ≤ t₀ / max B₁ 1 := min_le_right _ _
    have hm : 0 < max B₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc η * B₁
        ≤ (t₀ / max B₁ 1) * B₁ := mul_le_mul_of_nonneg_right h1 hB₁_nn
      _ ≤ (t₀ / max B₁ 1) * max B₁ 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ = t₀ := div_mul_cancel₀ t₀ hm.ne'
  have hint_comp : ∀ i : Fin n,
      Integrable (fun ω ↦ Real.exp ((η * B₁) * |ε i ω| ^ α)) P := fun i ↦ by
    have haesm_i : AEStronglyMeasurable (ε i) P :=
      (hA.hasLaw i).aemeasurable.aestronglyMeasurable
    have hle_s₀ : psiOrliczNorm α (ε i) P ≤ s₀ := by
      have hsup := Finset.le_sup' (fun j : Fin n ↦ psiOrliczNorm α (ε j) P) (Finset.mem_univ i)
      dsimp [s₀]; linarith
    let s₀NN : ℝ≥0 := ⟨s₀, hs₀_pos.le⟩
    have hs₀NN_pos : 0 < s₀NN := NNReal.coe_pos.mp hs₀_pos
    have hnorm_le : eOrliczPsiNorm α (ε i) P ≤ (s₀NN : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal (hA.memOrliczPsi i)]
      exact ENNReal.ofReal_le_ofReal hle_s₀
    have hlint1 := (eOrliczPsiNorm_le_coe_iff hα_pos haesm_i hs₀NN_pos).mp hnorm_le
    have hlint2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (t₀ * |ε i ω| ^ α)) ∂P ≤ 2 := by
      have hpt : ∀ ω : Ω, ENNReal.ofReal (Real.exp (t₀ * |ε i ω| ^ α)) =
          1 + ENNReal.ofReal (psiOrlicz α (|ε i ω| / s₀)) := fun ω ↦ by
        have harg : t₀ * |ε i ω| ^ α = (|ε i ω| / s₀) ^ α := by
          rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hs₀_pos.le) (abs_nonneg _)]
        rw [harg, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one
            (psiOrlicz_nonneg α (div_nonneg (abs_nonneg _) hs₀_pos.le)),
          psiOrlicz_def]
        congr 1; ring
      simp_rw [hpt]
      rw [lintegral_add_left measurable_const _, lintegral_const, measure_univ, mul_one]
      calc (1 : ℝ≥0∞) + ∫⁻ ω, ENNReal.ofReal (psiOrlicz α (|ε i ω| / s₀)) ∂P
          ≤ 1 + 1 := add_le_add le_rfl hlint1
        _ = 2 := by norm_num
    have hmeas_exp : ∀ c : ℝ,
        AEMeasurable (fun ω ↦ Real.exp (c * |ε i ω| ^ α)) P := fun c ↦
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le))).measurable).comp_aemeasurable
        (hA.hasLaw i).aemeasurable
    have hint_t₀ : Integrable (fun ω ↦ Real.exp (t₀ * |ε i ω| ^ α)) P := by
      refine ⟨(hmeas_exp t₀).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact hlint2.trans_lt ENNReal.ofNat_lt_top
    refine hint_t₀.mono' (hmeas_exp (η * B₁)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hηB₁_le (Real.rpow_nonneg (abs_nonneg _) α))
  have hindep_pow : iIndepFun (fun (i : Fin n) (ω : Ω) ↦ |ε i ω| ^ α) P :=
    hA.indep.comp (fun _ x ↦ |x| ^ α)
      (fun _ ↦ (continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le).measurable)
  have hint_sum : Integrable (fun ω ↦ Real.exp ((η * B₁) * ∑ i : Fin n, |ε i ω| ^ α)) P :=
    hindep_pow.integrable_exp_mul_sum_of_aemeasurable
      (fun i _ ↦ (continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le).measurable.comp_aemeasurable
        (hA.hasLaw i).aemeasurable)
      (fun i _ ↦ hint_comp i)
  have hlint_sum :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (η * A₀ + (η * B₁) * ∑ i : Fin n, |ε i ω| ^ α)) ∂P < ⊤ := by
    have hint_full : Integrable
        (fun ω ↦ Real.exp (η * A₀) * Real.exp ((η * B₁) * ∑ i : Fin n, |ε i ω| ^ α)) P :=
      hint_sum.const_mul (Real.exp (η * A₀))
    have hfin := (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun ω ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).mp hint_full.2
    simpa only [← Real.exp_add] using hfin
  refine ⟨η, hη_pos, ?_⟩
  let ν : Measure (Fin n → Fin n) := uniformOn (Set.univ : Set (Fin n → Fin n))
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let g : Ω → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (Real.exp (η * A₀ + (η * B₁) * ∑ i : Fin n, |ε i ω| ^ α))
  have hg_aem : AEMeasurable g P := by
    have hsum_aem : AEMeasurable (fun ω ↦ ∑ i : Fin n, |ε i ω| ^ α) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le).measurable.comp_aemeasurable
          (hA.hasLaw i).aemeasurable
    exact (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.add (measurable_const.mul measurable_id)))).comp_aemeasurable hsum_aem
  calc ∫⁻ z : Ω × (Fin n → Fin n),
        ENNReal.ofReal (Real.exp (η * ‖
          let εVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ε i z.1
          let y := linearRegressionData X β εVec
          let cRes := (centeredEstimatedResiduals X y).ofLp
          let εStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ cRes (z.2 i)
          bootstrapParamEstimate X (olsEstimator X y) εStar‖ ^ α))
        ∂(P.prod ν)
      ≤ ∫⁻ z : Ω × (Fin n → Fin n), g z.1 * (1 : ℝ≥0∞) ∂(P.prod ν) := by
        refine lintegral_mono fun z ↦ ?_
        rw [mul_one]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hb := hnorm_bound z
        dsimp only at hb ⊢
        calc η * _ ≤ η * (A₀ + B₁ * ∑ i : Fin n, |ε i z.1| ^ α) :=
              mul_le_mul_of_nonneg_left hb hη_pos.le
          _ = η * A₀ + (η * B₁) * ∑ i : Fin n, |ε i z.1| ^ α := by ring
    _ = (∫⁻ ω, g ω ∂P) * (∫⁻ _k : Fin n → Fin n, (1 : ℝ≥0∞) ∂ν) :=
        lintegral_prod_mul hg_aem aemeasurable_const
    _ = ∫⁻ ω, g ω ∂P := by rw [lintegral_const, measure_univ, mul_one, mul_one]
    _ < ⊤ := hlint_sum

/-! ### Section IV: Concentration-Conditional Safety Guarantees -/

/-- Conditional out-of-sample safety reduction (abstract form of Corollary 1,
equation (10), lines 531–536): consider the distributionally robust optimization problem (5) with
ambiguity set (9). For *any* Wasserstein radius $\epsilon$ satisfying the concentration bound
$P(d_q(\Phi(F), \Phi_k^*(\hat{F}_n)) \ge \epsilon) \le \delta$, if for each realization $\omega$
the decision $\hat{x}_{n,k}^*(\omega)$ is feasible for problem (5), then for every
$j = 1, \dots, m$,
$$P\left(\rho_{\Phi(F)}\left(a_j(\hat{\beta}_n)^T \hat{x}_{n,k}^* -
  b_j(\hat{\beta}_n)\right) \le \Delta_j\right) \ge 1 - \delta.$$
Note: Theorem 1 does not supply such an $\epsilon$ in general (see
`Refutations.lean`), so Corollary 1 instantiated with Theorem 1's radius is not formalized; this
theorem captures the valid ball-inclusion step whenever a concentration radius $\epsilon$ holds. -/
theorem outOfSample_safety_guarantee_of_concentration {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {m p d k : ℕ} (q : ℝ≥0∞)
    (ρ : Measure (EuclideanSpace ℝ (Fin p)) → (EuclideanSpace ℝ (Fin p) → ℝ) → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (Δ : Fin m → ℝ)
    (PhiF : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure PhiF]
    (βStar : Ω → Fin k → EuclideanSpace ℝ (Fin p))
    {ε δ : ℝ}
    (hconc : P.real {ω |
      ε ≤ wassersteinDist q PhiF (empiricalBootstrapParamDist (βStar ω))} ≤ δ)
    (hfin : ∀ ω, TauCeti.wassersteinEDist q PhiF
      (empiricalBootstrapParamDist (βStar ω)) ≠ ⊤)
    (xStar : Ω → EuclideanSpace ℝ (Fin d))
    (hfeas : ∀ ω, IsDRRiskFeasible ρ (bootstrapAmbiguitySet q (βStar ω) ε) a b Δ (xStar ω))
    (j : Fin m)
    (hmeas_bad : NullMeasurableSet {ω |
      ε ≤ wassersteinDist q PhiF (empiricalBootstrapParamDist (βStar ω))} P) :
    1 - δ ≤ P.real {ω |
      ρ PhiF (fun β ↦ affineSafetyViolation (a j) (b j) β (xStar ω)) ≤ Δ j} := by
  let Bad : Set Ω := {ω |
    ε ≤ wassersteinDist q PhiF (empiricalBootstrapParamDist (βStar ω))}
  let Safe : Set Ω := {ω |
    ρ PhiF (fun β ↦ affineSafetyViolation (a j) (b j) β (xStar ω)) ≤ Δ j}
  have hsub : Badᶜ ⊆ Safe := by
    intro ω hω
    have hlt : wassersteinDist q PhiF (empiricalBootstrapParamDist (βStar ω)) < ε :=
      not_le.mp hω
    have hmem : PhiF ∈ bootstrapAmbiguitySet q (βStar ω) ε := by
      rw [mem_bootstrapAmbiguitySet_iff]
      refine ⟨inferInstance, ?_⟩
      rw [← ENNReal.ofReal_toReal (hfin ω), ← wassersteinDist_def]
      exact ENNReal.ofReal_le_ofReal hlt.le
    exact (isDRRiskFeasible_iff.mp (hfeas ω)) j PhiF hmem
  have hcompl_eq : P.real Badᶜ = 1 - P.real Bad := by
    rw [measureReal_compl₀ hmeas_bad, probReal_univ]
  calc 1 - δ ≤ 1 - P.real Bad := sub_le_sub_left hconc 1
    _ = P.real Badᶜ := hcompl_eq.symm
    _ ≤ P.real Safe := measureReal_mono hsub

/-- Unbiasedness of the ordinary least squares estimator $\hat{\beta}_n$ under Assumption 1
(used in the proof of Theorem 2, line 545): for $y_n = X_n \beta + \varepsilon_n$ with
invertible Gram matrix $X_n^T X_n$, every component $r \in \text{Fin } p$ satisfies
$$\mathbf{E}[\hat{\beta}_{nr}] = \beta_r.$$ -/
theorem AlphaSubExpNoiseAssumption.integral_olsEstimator_eq {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} (hX : IsUnit (gramMatrix X).det)
    (β : EuclideanSpace ℝ (Fin p))
    {ε : Fin n → Ω → ℝ} {F : Measure ℝ} {σ α K : ℝ}
    (hA : AlphaSubExpNoiseAssumption P n ε F σ α K) (r : Fin p) :
    ∫ ω, (olsEstimator X
      (linearRegressionData X β (WithLp.toLp 2 (fun i ↦ ε i ω)))).ofLp r ∂P =
      β.ofLp r := by
  have hint_ε : ∀ i : Fin n, Integrable (ε i) P := fun i ↦
    (hA.memOrliczPsi i).integrable (by linarith [hA.two_lt_alpha])
      (hA.hasLaw i).aemeasurable.aestronglyMeasurable
  have hdecomp : ∀ ω : Ω,
      (olsEstimator X
        (linearRegressionData X β (WithLp.toLp 2 (fun i ↦ ε i ω)))).ofLp r =
      β.ofLp r + ∑ i : Fin n, olsMatrix X r i * ε i ω := fun ω ↦ by
    rw [olsEstimator_linearRegressionData hX β (WithLp.toLp 2 (fun i ↦ ε i ω)),
      WithLp.ofLp_add, Pi.add_apply]
    rfl
  simp_rw [hdecomp]
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin n, olsMatrix X r i * ε i ω) P := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      exact ((hint_ε i).const_mul (olsMatrix X r i)).add ih
  have hsum_zero : ∫ ω, (∑ i : Fin n, olsMatrix X r i * ε i ω) ∂P = 0 := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      have hint_s : Integrable (fun ω ↦ ∑ l ∈ s, olsMatrix X r l * ε l ω) P := by
        clear ih his
        induction s using Finset.induction_on with
        | empty => simp
        | insert l s' hls' ih' =>
          simp_rw [Finset.sum_insert hls']
          exact ((hint_ε l).const_mul _).add ih'
      simp_rw [Finset.sum_insert his]
      rw [integral_add ((hint_ε i).const_mul _) hint_s, integral_const_mul,
        hA.integral_eq_zero i, mul_zero, zero_add, ih]
  rw [integral_add (integrable_const (β.ofLp r)) hsum_int, integral_const,
    probReal_univ, smul_eq_mul, one_mul, hsum_zero, add_zero]

/-- Under a mean-zero residual distribution $F \in \mathcal{M}(\mathbb{R})$, the parameter
estimate distribution $\Phi_\beta(F)$ has expectation $\beta$, so for any affine constraint
violation $g(\tilde{\beta}) = a_j(\tilde{\beta})^T x - b_j(\tilde{\beta})$ that is affine in
$\tilde{\beta}$ (i.e., $g(\beta + \delta) = g(\beta) + \langle u, \delta \rangle$),
$$\mathbf{E}_{\tilde{\beta} \sim \Phi_\beta(F)}[a_j(\tilde{\beta})^T x - b_j(\tilde{\beta})] =
  a_j(\beta)^T x - b_j(\beta).$$ -/
theorem integral_paramDist_affine_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β : EuclideanSpace ℝ (Fin p)) {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF_int : Integrable id F) (hF_mean : ∫ z : ℝ, z ∂F = 0)
    (g : EuclideanSpace ℝ (Fin p) → ℝ) (u : EuclideanSpace ℝ (Fin p))
    (hg_aff : ∀ δ : EuclideanSpace ℝ (Fin p), g (β + δ) = g β + u.ofLp ⬝ᵥ δ.ofLp) :
    ∫ b, g b ∂(paramDist X β F) = g β := by
  let μN : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ F
  have hmap1 : paramDist X β F =
      μN.map (fun v : Fin n → ℝ ↦
        β + (olsMatrix X).toEuclideanLin (WithLp.toLp 2 v)) := by
    rw [paramDist_def, iidResidualVecDist_def]
    exact Measure.map_map (continuous_const.add
      (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional).measurable
      (WithLp.measurable_toLp 2 _)
  have hg_cont : Continuous g := by
    have heq : g = fun b : EuclideanSpace ℝ (Fin p) ↦
        g β + u.ofLp ⬝ᵥ (b - β).ofLp := by
      funext b
      have := hg_aff (b - β)
      rwa [add_sub_cancel] at this
    rw [heq]
    refine continuous_const.add ?_
    simp only [dotProduct, WithLp.ofLp_sub, Pi.sub_apply]
    fun_prop
  have hcomp_meas : Measurable (fun v : Fin n → ℝ ↦
      β + (olsMatrix X).toEuclideanLin (WithLp.toLp 2 v)) :=
    ((continuous_const.add
      (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional).comp
      (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm.continuous).measurable
  rw [hmap1, integral_map hcomp_meas.aemeasurable hg_cont.aestronglyMeasurable]
  simp_rw [hg_aff]
  let w : Fin n → ℝ := (olsMatrix X)ᵀ *ᵥ u.ofLp
  have hdot_eq : ∀ v : Fin n → ℝ,
      u.ofLp ⬝ᵥ ((olsMatrix X).toEuclideanLin (WithLp.toLp 2 v)).ofLp =
      ∑ i : Fin n, w i * v i := fun v ↦ by
    change u.ofLp ⬝ᵥ (olsMatrix X *ᵥ v) = ((olsMatrix X)ᵀ *ᵥ u.ofLp) ⬝ᵥ v
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simp_rw [hdot_eq]
  have hint_coord : ∀ i : Fin n, Integrable (fun v : Fin n → ℝ ↦ v i) μN := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ F) i
    exact (hmp.integrable_comp_of_integrable hF_int)
  have hmean_coord : ∀ i : Fin n, ∫ v : Fin n → ℝ, v i ∂μN = 0 := fun i ↦ by
    have hmap_eval : μN.map (fun v : Fin n → ℝ ↦ v i) = F :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ F) i).map_eq
    have hmeas_eval : AEMeasurable (fun v : Fin n → ℝ ↦ v i) μN :=
      (measurable_pi_apply i).aemeasurable
    calc ∫ v : Fin n → ℝ, v i ∂μN
        = ∫ z : ℝ, z ∂(μN.map (fun v : Fin n → ℝ ↦ v i)) :=
            (integral_map (f := id) hmeas_eval aestronglyMeasurable_id).symm
      _ = ∫ z : ℝ, z ∂F := by rw [hmap_eval]
      _ = 0 := hF_mean
  have hsum_int : Integrable (fun v : Fin n → ℝ ↦ ∑ i : Fin n, w i * v i) μN := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      exact ((hint_coord i).const_mul (w i)).add ih
  have hsum_zero : ∫ v : Fin n → ℝ, (∑ i : Fin n, w i * v i) ∂μN = 0 := by
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      have hint_s : Integrable (fun v : Fin n → ℝ ↦ ∑ l ∈ s, w l * v l) μN := by
        clear ih his
        induction s using Finset.induction_on with
        | empty => simp
        | insert l s' hls' ih' =>
          simp_rw [Finset.sum_insert hls']
          exact ((hint_coord l).const_mul _).add ih'
      simp_rw [Finset.sum_insert his]
      rw [integral_add ((hint_coord i).const_mul _) hint_s, integral_const_mul,
        hmean_coord i, mul_zero, zero_add, ih]
  rw [integral_add (integrable_const (g β)) hsum_int, integral_const,
    probReal_univ, smul_eq_mul, one_mul, hsum_zero, add_zero]

/-- Conditional expected-value safety reduction (abstract form of the unlabeled Theorem 2,
equation (11), lines 538–546): consider the distributionally robust optimization problem (5) with
bootstrap-based ambiguity set (9) for the expected value risk measure $\rho_Q(z) = \int z \, dQ$
with risk limit $\Delta_j = 0$. For *any* Wasserstein radius $\epsilon$ satisfying the concentration
bound $P(d_q(\Phi(F), \Phi_k^*(\hat{F}_n)) \ge \epsilon) \le \delta$, if the constraints
$a_j(\tilde{\beta})^T x - b_j(\tilde{\beta})$ are affine in $\tilde{\beta}$, then for any
DR-feasible decision $\hat{x}_{n,k}^*$ and every $j = 1, \dots, m$,
$$P\left(a_j(\beta)^T \hat{x}_{n,k}^* - b_j(\beta) \le 0\right) \ge 1 - \delta.$$
Note: Theorem 1 does not supply such an $\epsilon$ in general (see
`Refutations.lean`), so this theorem captures the valid unbiasedness-plus-inclusion reduction
for any valid concentration radius $\epsilon$. -/
theorem expected_value_safety_guarantee_of_concentration {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {n m p d k : ℕ} (q : ℝ≥0∞)
    (X : Matrix (Fin n) (Fin p) ℝ) (β : EuclideanSpace ℝ (Fin p))
    {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF_int : Integrable id F) (hF_mean : ∫ z : ℝ, z ∂F = 0)
    (a : Fin m → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (b : Fin m → EuclideanSpace ℝ (Fin p) → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p))
    (haff : ∀ (j : Fin m) (x : EuclideanSpace ℝ (Fin d)) (δ : EuclideanSpace ℝ (Fin p)),
      affineSafetyViolation (a j) (b j) (β + δ) x =
        affineSafetyViolation (a j) (b j) β x + (u j x).ofLp ⬝ᵥ δ.ofLp)
    (βStar : Ω → Fin k → EuclideanSpace ℝ (Fin p))
    {ε δ : ℝ}
    (hconc : P.real {ω |
      ε ≤ wassersteinDist q (paramDist X β F) (empiricalBootstrapParamDist (βStar ω))} ≤ δ)
    (hfin : ∀ ω, TauCeti.wassersteinEDist q (paramDist X β F)
      (empiricalBootstrapParamDist (βStar ω)) ≠ ⊤)
    (xStar : Ω → EuclideanSpace ℝ (Fin d))
    (hfeas : ∀ ω, IsDRRiskFeasible (fun Q g ↦ ∫ z, g z ∂Q)
      (bootstrapAmbiguitySet q (βStar ω) ε) a b (fun _ ↦ 0) (xStar ω))
    (j : Fin m)
    (hmeas_bad : NullMeasurableSet {ω |
      ε ≤ wassersteinDist q (paramDist X β F) (empiricalBootstrapParamDist (βStar ω))} P) :
    1 - δ ≤ P.real {ω | affineSafetyViolation (a j) (b j) β (xStar ω) ≤ 0} := by
  have : IsProbabilityMeasure (paramDist X β F) := by
    rw [paramDist_def]
    have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin n) ↦
        β + (olsMatrix X).toEuclideanLin ε) :=
      continuous_const.add (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional
    exact ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hcor := outOfSample_safety_guarantee_of_concentration P q (fun Q g ↦ ∫ z, g z ∂Q) a b
    (fun _ ↦ 0) (paramDist X β F) βStar hconc hfin xStar hfeas j hmeas_bad
  have heq : ∀ ω : Ω,
      (∫ z, affineSafetyViolation (a j) (b j) z (xStar ω) ∂(paramDist X β F)) =
        affineSafetyViolation (a j) (b j) β (xStar ω) := fun ω ↦
    integral_paramDist_affine_eq X β hF_int hF_mean
      (fun z ↦ affineSafetyViolation (a j) (b j) z (xStar ω)) (u j (xStar ω)) (haff j (xStar ω))
  simpa only [heq] using hcor

end Papers.arxiv_2112_13932
